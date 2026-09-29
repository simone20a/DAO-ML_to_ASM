asm TravelhiveAgg

import ../lib/StandardLibrary

import ../lib/CTLLibrary



signature : 

    abstract domain Permission

    abstract domain Entity

    enum domain EntityType = {ROLE, COMMITTEE}

    enum domain Operation = {GRANTPERM, REVOKEPERM}

    abstract domain User

	

    static controls : Prod(Entity, Entity) -> Boolean

    controlled associate : Prod(Entity, Permission) -> Boolean

    static aggregationRole : Prod(Entity, Entity) -> Boolean

    static aggregationCommittee : Prod(Entity, Entity) -> Boolean

    static type : Entity -> EntityType

    



    // Roles

    static institutional_representative : Entity

    static ddmo_board_member : Entity

    static ddmo_member : Entity

    static travelhiveowner : Entity



    // Committees

    static ddmo_council : Entity

    // Permissions

    static request_ddmo_change : Permission

    static update_destination_portal : Permission

    static liquidate_ddmo : Permission

    static ddmo_council_voting_right : Permission

    static ddmo_council_proposal_right : Permission   



    

    

    derived controlledBy : Prod(Entity, Entity) -> Boolean

    derived hasPermission : Prod(Entity, Permission) -> Boolean



    // Monitored functions (sender actions)

    monitored sender : Entity

    

    monitored mEntity : Entity

    monitored mPermission : Permission

    monitored mOperation : Operation



definitions : 



    function type ($e in Entity) =

        switch $e

            case ddmo_council : COMMITTEE

            otherwise ROLE

        endswitch



    function controls ($owner in Entity, $control in Entity) = 

            switch $owner

                case ddmo_council :

                    switch $control

                        case ddmo_board_member : true

                        otherwise false

                    endswitch

                case institutional_representative : false

                case ddmo_board_member : false

                case ddmo_member : false

                case travelhiveowner : false

                otherwise false

            endswitch



	function aggregationRole ($e in Entity, $a in Entity) =
		switch $e
			case institutional_representative:
				switch $a
					case ddmo_member : true
					case ddmo_board_member : true
					otherwise false
				endswitch
			case ddmo_board_member:
				switch $a
					case ddmo_member : true
					otherwise false
				endswitch
			otherwise false
		endswitch

        

    function aggregationCommittee ($e in Entity, $a in Entity) =

            false





    function controlledBy ($e in Entity, $sender in Entity) =

        if controls($sender, $e) then

            true

        else

            if type($e) = ROLE then

            	(exists $role in Entity with aggregationRole($e, $role) and controls($sender, $role))

            else

                (exists $committee in Entity with aggregationCommittee($e, $committee) and controls($sender, $committee))

            endif

        endif

        





    function hasPermission ($e in Entity, $p in Permission) = 

        if associate($e, $p) then

            true

        else

            if type($e) = ROLE then

                (exists $role in Entity with aggregationRole($e, $role) and associate($role, $p))

            else

                (exists $committee in Entity with aggregationCommittee($e, $committee) and associate($committee, $p))

            endif

        endif





    



    rule r_grantPermission ($e in Entity, $p in Permission) = 

        if hasPermission(sender, $p) and controlledBy($e, sender) then 

            associate($e, $p) := true

        endif



    rule r_revokePermission ($e in Entity, $p in Permission) = 

        if hasPermission(sender, $p) and controlledBy($e, sender) then 

            associate($e, $p) := false

        endif

















    main rule r_Main = 

        

            switch mOperation

                

                case GRANTPERM : r_grantPermission[mEntity, mPermission]

                case REVOKEPERM : r_revokePermission[mEntity, mPermission]

            endswitch




default init s0:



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



           

            otherwise false

        endswitch



    

        

    
