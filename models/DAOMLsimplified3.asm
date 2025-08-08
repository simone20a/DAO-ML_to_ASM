/*
Third Model simplification: 
    implements : 
    - Model only the permissions concerning the specification
    - All the roles/committees
    - No Actors
    - No Governance areas

    - Control relations
    - Association Relation
    - Aggregation Relation
    - No Into relation (associates permissions inside governance areas)
    - No Roles to Actors association
    - Entity type (ROLE, COMMITTEE)

    - Supported operations : (GRANTPERM, REVOKEPERM)

    The Permissions and Control inheritance are checked by implementing a new control relation / aggregation relation when an inductive property occurs (if Role A aggregates Role B, and Role B aggregates a Role C, then a new aggregation relation is created between Role A and Role C)
*/

asm DAOMLsimplified3

import ../lib/StandardLibrary
import ../lib/CTLLibrary

signature : 
    abstract domain User
    abstract domain Entity
    abstract domain Permission

    enum domain EntityType = {ROLE, COMMITTEE}
    enum domain Operation = {GRANTPERM, REVOKEPERM}

    controlled controlledRelation : Entity -> Entity
    
    controlled permissionRelation : Prod(Entity, Permission) -> Boolean

    controlled aggregationRelation : Prod(Entity, Entity) -> Boolean

    controlled type : Entity -> EntityType

    // Roles
    static worker : Entity
    static freelancer : Entity
    static host : Entity
    static ddmo_member : Entity
    static ddmo_board_member : Entity
    static magister : Entity
    static institutional_representative : Entity
    static student : Entity
    static analyst : Entity
    static mentor : Entity

    static owner_role : Entity
    
    // Committees
    static ddmo_council : Entity

    // Permissions
    // static supply_service : Permission
    // static propose_task_delegation : Permission
    // static execute_task : Permission
    // static share_task : Permission

    static request_ddmo_change : Permission

    // static report_task_unaccomplishment : Permission
    // static block_user : Permission
    // static trigger_dispute_resolution : Permission
    // static oversee_dispute : Permission
    // static approve_kyb : Permission
    // static resolve_dispute : Permission

    // static access_data : Permission
    // static update_destination_portal : Permission
    // static approve_ai_recommendations : Permission
	
	// static update_duration_user_block : Permission
    // static update_number_council_partecipants : Permission
	
    // static suspend_ddmo : Permission
    // static liquidate_ddmo : Permission
    // static merge_ddmo : Permission
    

    //derived functions
    derived hasPermission : Prod(Entity, Permission) -> Boolean
    derived controlledBy : Prod(Entity, Entity) -> Boolean

    

    // Users
    static owner : User
    static user2 : User
    static user3 : User
    static user4 : User


    // Monitored functions (sender actions)
    controlled mSender : User
    controlled mUser : User
    monitored mEntitySender : Entity
    monitored mEntity : Entity
    monitored mPermission : Permission
    monitored mOperation : Operation


    controlled dControlledby : Boolean
    controlled dHaspermission : Boolean

definitions :

    function hasPermission ($e in Entity, $p in Permission) = 
        (permissionRelation($e, $p) or (exist $e1 in Entity with aggregationRelation($e, $e1) and permissionRelation($e1, $p)))

    function controlledBy ($e1 in Entity, $e2 in Entity) = 
        (controlledRelation($e1) = $e2 or (exist $e in Entity with aggregationRelation($e1, $e) and controlledRelation($e) = $e2))

    rule r_grantPermission ($sender in Entity, $e in Entity, $p in Permission) = 
        if (hasPermission($sender, $p)) and (controlledBy($e, $sender)) then 
            permissionRelation($e, $p) := true
        endif

    rule r_revokePermission ($sender in Entity, $e in Entity, $p in Permission) = 
        par
            dControlledby := controlledBy($e, $sender)
            dHaspermission := hasPermission($sender, $p)
            if hasPermission($sender, $p) and controlledBy($e, $sender) then 
                permissionRelation($e, $p) := false
            endif
        endpar


    // invariant over hasPermission :  not (hasPermission(student, update_duration_user_block))
    // CTLSPEC ag(hasPermission(institutional_representative, update_duration_user_block) implies ef(not hasPermission(institutional_representative, update_duration_user_block)))
    // CTLSPEC not ef(hasPermission(institutional_representative, update_duration_user_block))
    // invariant over hasPermission : not (hasPermission(student, update_duration_user_block))
    
    
    // invariant over hasPermission : (not hasPermission(institutional_representative, update_duration_user_block)) and (not hasPermission(institutional_representative, update_number_council_partecipants))
    // invariant over hasPermission : not (hasPermission(ddmo_member, liquidate_ddmo))
    // invariant over hasPermission : hasPermission(ddmo_council, suspend_ddmo)
    // CTLSPEC ef(hasPermission(mentor, propose_task_delegation))
    CTLSPEC not ef(hasPermission(student, request_ddmo_change) and ex(mEntity = ddmo_council and mOperation = REVOKEPERM and hasPermission(student, request_ddmo_change) = false))
    // CTLSPEC ef(hasPermission(magister, block_user) and ex(not hasPermission(magister, block_user)))




    main rule r_Main = 
    	choose $s in Entity, $e in Entity, $p in Permission, $o in Operation with $s != $e do
            switch $o
                case GRANTPERM : r_grantPermission[$s, $e, $p]
                case REVOKEPERM : r_revokePermission[$s, $e, $p]
            endswitch
            // switch mOperation
            //     case GRANTPERM : r_grantPermission[mEntitySender, mEntity, mPermission]
            //     case REVOKEPERM : r_revokePermission[mEntitySender, mEntity, mPermission]
            // endswitch




default init s0:

     function controlledRelation ($owner in Entity) = 
         switch $owner
            case worker : owner_role
            case freelancer : owner_role
            case host : owner_role
            case student : owner_role
            case analyst : owner_role
            case ddmo_council : owner_role
            case ddmo_member : owner_role
            case magister : owner_role
            case institutional_representative : owner_role
            case ddmo_board_member : ddmo_council
            case mentor : owner_role
         endswitch
    

     function permissionRelation ($e in Entity, $p in Permission) =
		switch $e
		    case ddmo_member : 
		        switch $p
		            // case update_duration_user_block : true
                    // case update_number_council_partecipants : true
                    // case block_user : true
                    case request_ddmo_change : true
		            otherwise false
		        endswitch
		    otherwise false
		endswitch
		
	function aggregationRelation ($e in Entity, $into in Entity) =
        switch $e
		    case worker : 
		        switch $into
		            case ddmo_member : true
		            otherwise false
		        endswitch
		    case freelancer : 
		        switch $into
		            case ddmo_member : true
		            otherwise false
		        endswitch
		    case host : 
		        switch $into
		            case ddmo_member : true
		            otherwise false
		        endswitch
		    case ddmo_member : 
		        false
		    case magister : 
		        switch $into
		            case ddmo_board_member : true
                    case ddmo_member : true
		            otherwise false
		        endswitch
		    case ddmo_board_member : 
		        switch $into
		            case ddmo_member : true
		            otherwise false
		        endswitch
		    case institutional_representative : 
		        switch $into
		            case ddmo_board_member : true
                    case ddmo_member : true
		            otherwise false
		        endswitch
		    case student : 
		        switch $into
		            case ddmo_member : true
		            otherwise false
		        endswitch
		    case analyst : 
		        switch $into
		            case ddmo_member : true
		            otherwise false
		        endswitch
		    case mentor : 
		        switch $into
		            case ddmo_board_member : true
                    case ddmo_member : true
		            otherwise false
		        endswitch
		    case ddmo_council : 
		        false
		    otherwise false
		endswitch
        
    function type ($e in Entity) =
         switch $e
             case ddmo_council : COMMITTEE
             otherwise ROLE
         endswitch
