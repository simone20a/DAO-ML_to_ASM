asm Travelhive



import ../lib/StandardLibrary





signature : 

    abstract domain User

    abstract domain Permission

    abstract domain Entity

    abstract domain GovernanceArea

    enum domain EntityType = {ROLE, COMMITTEE}

    enum domain Operation = {ASSIGNROLE, REVOKEROLE, GRANTPERM, REVOKEPERM }



	

    controlled controls : Prod(Entity, Entity) -> Boolean

    

    controlled associate : Prod(Entity, Permission) -> Boolean



    controlled aggregationRole : Entity -> Entity

    controlled aggregationCommittee : Entity -> Entity



    controlled into : Permission -> GovernanceArea



    controlled roles : User -> Entity



    controlled type : Entity -> EntityType



    // Roles

    

    static institutional_representative : Entity

    

    static ddmo_board_member : Entity

    

    static ddmo_member : Entity

    

    static travelhiveowner : Entity

    

    static owner_role : Entity // for owner - controls all the roles - has all the permissions



    // Committees

    

    static ddmo_council : Entity

    

    // Permissions

    

    static request_ddmo_change : Permission

    

    static update_destination_portal : Permission

    

    static liquidate_ddmo : Permission

    

    static ddmo_council_voting_right : Permission

    

    static ddmo_council_proposal_right : Permission

       



    // Governance Areas

    

    static ddmo_membership : GovernanceArea

    

    static dao_upgrades : GovernanceArea

    

    static ddmo_restructuring : GovernanceArea

    

    // Users

    

    static councilUser : User
    static user1 : User
    static user2 : User
    static user3 : User

    derived controlledBy : Prod(Entity, Entity) -> Boolean

    derived hasPermission : Prod(Entity, Permission) -> Boolean



    // Monitored functions (sender actions)

    monitored sender : User

    monitored mUser : User

    monitored mEntity : Entity

    monitored mPermission : Permission

    monitored mOperation : Operation
    
    
    controlled a : Integer



definitions : 



    function controlledBy ($e in Entity, $sender in Entity) =

        if controls($sender, $e) then

            true

        else

        	if isDef(aggregationRole($sender)) then

                controlledBy(aggregationRole($sender), $e)

            else 

            	if isDef(aggregationCommittee($sender)) then

            		controlledBy(aggregationCommittee($sender), $e)

            	else

                	false

                endif

            endif

        endif

        



    function hasPermission ($e in Entity, $p in Permission) = 

        if associate($e, $p) then

            true

        else

            if isDef(aggregationRole($e)) then

                hasPermission(aggregationRole($e), $p)

            else

                if isDef(aggregationCommittee($e)) then

            		hasPermission(aggregationCommittee($e), $p)

            	else

                	false

                endif

            endif

        endif





    rule r_assignRole ($u in User, $e in Entity) = 

	    if isDef(roles($u)) then

	        if controlledBy(roles($u), roles(sender)) and controlledBy($e, roles(sender)) then 

	            roles($u) := $e

	        endif

	    else

	    	if controlledBy($e, roles(sender)) then

	    		roles($u) := $e

	    	endif

	    endif



    rule r_revokeRole ($u in User, $e in Entity) = 

	    if isDef(roles($u)) then

	        if controlledBy(roles($u), roles(sender)) and controlledBy($e, roles(sender)) then 

	            roles($u) := undef

	        endif

	    endif



    rule r_grantPermission ($e in Entity, $p in Permission) = 
		par
			a := print("test")
		    if hasPermission(roles(sender), $p) and controlledBy($e, roles(sender)) then 
		
		        associate($e, $p) := true
		
		    endif
		    
		endpar



    rule r_revokePermission ($e in Entity, $p in Permission) = 

        if hasPermission(roles(sender), $p) and controlledBy($e, roles(sender)) then 

            associate($e, $p) := false

        endif





    

    

    

    





    main rule r_Main = 

        if isDef(roles(sender)) then

            switch mOperation

                case ASSIGNROLE : r_assignRole[mUser, mEntity]

                case REVOKEROLE : r_revokeRole[mUser, mEntity]

                case GRANTPERM : r_grantPermission[mEntity, mPermission]

                case REVOKEPERM : r_revokePermission[mEntity, mPermission]

                

                    

                

            endswitch

        endif



        





default init s0:



    function controls ($owner in Entity, $control in Entity) = 

        switch $owner

            

            case ddmo_council :

                

                switch $control

                    

                    case ddmo_board_member : true

                    

                    otherwise false

                endswitch

                

            



            case owner_role : 

                switch $control

                    

                    case institutional_representative : true

                    

                    case ddmo_board_member : true

                    

                    case ddmo_member : true

                    

                    case travelhiveowner : true

                    

                    

                    case ddmo_council : true

                    

                    otherwise false

                endswitch



            

            case institutional_representative :

                false

            

            case ddmo_board_member :

                false

            

            case ddmo_member :

                false

            

            case travelhiveowner :

                false

            

            otherwise false

        endswitch



    function associate($e in Entity, $p in Permission) = 

        switch $e

            

                

            case institutional_representative :

                switch $p

                    

                    case request_ddmo_change : true

                    

                    otherwise false

                endswitch

                

            

                

            case ddmo_board_member :

                switch $p

                    

                    case request_ddmo_change : true

                    

                    otherwise false

                endswitch

                

            

                

            case ddmo_member :

                switch $p

                    

                    case request_ddmo_change : true

                    

                    otherwise false

                endswitch

                

            

                

            case travelhiveowner :

                switch $p

                    

                    case request_ddmo_change : true

                    

                    case update_destination_portal : true

                    

                    case liquidate_ddmo : true

                    

                    case ddmo_council_voting_right : true

                    

                    case ddmo_council_proposal_right : true

                    

                    otherwise false

                endswitch

                

            

            

            

                

            case ddmo_council :

                switch $p

                    

                    case update_destination_portal : true

                    

                    case liquidate_ddmo : true

                    

                    otherwise false

                endswitch

                

            



            case owner_role : 

                switch $p

                

                    case request_ddmo_change : true

                

                    case update_destination_portal : true

                

                    case liquidate_ddmo : true

                

                    case ddmo_council_voting_right : true

                

                    case ddmo_council_proposal_right : true

                

                    otherwise false

                endswitch

            

            otherwise false

        endswitch



    function aggregationRole ($e in Entity) =

	    if type($e) = ROLE then

            

	        switch $e

                

                    

                case institutional_representative : ddmo_board_member

                    

                

                    

                case ddmo_board_member : ddmo_member

                    

                

                    

                

                    

                

	            otherwise undef

	        endswitch

            

        endif

        

    function aggregationCommittee ($e in Entity) =
        undef


    function into ($p in Permission) = 

        

        switch $p

            

            case request_ddmo_change : ddmo_membership

            

            case update_destination_portal : dao_upgrades

            

            case liquidate_ddmo : ddmo_restructuring

            

            case ddmo_council_voting_right : undef

            

            case ddmo_council_proposal_right : undef

            

        endswitch

        



    function roles ($u in User) = 

        switch $u 

            case councilUser : ddmo_council
            case user1 : ddmo_member
            case user2 : ddmo_board_member
            case user3 : institutional_representative       

        endswitch

        

    function type ($e in Entity) =

        switch $e

            

                

            case ddmo_council : COMMITTEE

                

            otherwise ROLE

            

        endswitch
