/*
Second Model simplification: 
    The complete DAO-ML model, it implements : 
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

    The Permissions and Control inheritance are checked by allowing the Role A to grant a control relation or permission to a Role B if Role B aggregates Role A. (Supported by NuSMV, however, the model do not behave like the DAO-ML model)
*/

asm DAOMLsimplified2

import ../lib/StandardLibrary
import ../lib/CTLLibrary

signature : 
    abstract domain User
    abstract domain Entity
    abstract domain Permission

    enum domain EntityType = {ROLE, COMMITTEE}
    enum domain Operation = {GRANTPERM, REVOKEPERM, GRANTCONTROL}

    controlled controlledBy : Entity -> Entity
    
    controlled hasPermission : Prod(Entity, Permission) -> Boolean

    controlled aggregationRelation : Entity -> Entity

    // controlled roles : User -> Entity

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
//    static supply_service : Permission
    // static propose_task_delegation : Permission
//    static execute_task : Permission
//    static share_task : Permission
//
    // static request_ddmo_change : Permission
//
//    static report_task_unaccomplishment : Permission
//    static block_user : Permission
//    static trigger_dispute_resolution : Permission
//    static oversee_dispute : Permission
//    static approve_kyb : Permission
//    static resolve_dispute : Permission
//
//    static access_data : Permission
//    static update_destination_portal : Permission
//    static approve_ai_recommendations : Permission
//	
	  static update_duration_user_block : Permission
//	  static update_number_council_partecipants : Permission
	
//	  static suspend_ddmo : Permission
	//   static liquidate_ddmo : Permission
//	  static merge_ddmo : Permission
    
    

    // Users
    static owner : User
    static user2 : User
    static user3 : User
    static user4 : User
    // static user5 : User
    // static user6 : User
    // static user7 : User
    // static user8 : User
    // static user9 : User
    // static user10 : User
    // static user11 : User


    // Monitored functions (sender actions)
    controlled mSender : User
    controlled mUser : User
    controlled mEntity : Entity
    controlled mPermission : Permission
    controlled mOperation : Operation

definitions :
        

    rule r_grantPermission ($sender in Entity, $e in Entity, $p in Permission) = 
        if (hasPermission($sender, $p)) and (controlledBy($e) = $sender or aggregationRelation($e) = $sender) then 
            hasPermission($e, $p) := true
        endif

    rule r_revokePermission ($sender in Entity, $e in Entity, $p in Permission) = 
        if hasPermission($sender, $p) and controlledBy($e) = $sender then 
            hasPermission($e, $p) := false
        endif
        
   rule r_grantControl ($sender in Entity, $e in Entity) = 
       if aggregationRelation($e) = $sender  then 
           controlledBy($e) := controlledBy($sender)
       endif
       
        
        
    // invariant over hasPermission : not hasPermission(ddmo_member, liquidate_ddmo)
    // invariant over hasPermission : hasPermission(ddmo_council, suspend_ddmo)
    // invariant over hasPermission : (not hasPermission(institutional_representative, update_duration_user_block)) and (not hasPermission(institutional_representative, update_number_council_partecipants))
    // CTLSPEC ef(hasPermission(mentor, propose_task_delegation))
    // CTLSPEC not ef(hasPermission(student, request_ddmo_change))
    // CTLSPEC ef(roles(user2) = ddmo_council)
    CTLSPEC not ef(hasPermission(student, update_duration_user_block) and ex(not hasPermission(student, update_duration_user_block)))
    // invariant over hasPermission :  not (hasPermission(student, update_duration_user_block))
    // invariant over controlledBy :  not (controlledBy(student) = ddmo_council)
    // invariant over hasPermission : (forall $e in Entity with (aggregationRelation($e) = ddmo_member and $e != ddmo_board_member) implies not hasPermission($e, update_duration_user_block))



    main rule r_Main = 
        // let ($s = mSender, $u = mUser, $e = mEntity, $p = mPermission, $o = mOperation) in
        //     switch $o
        //         case ASSIGNROLE : r_assignRole[$s, $u, $e]
        //         case REVOKEROLE : r_revokeRole[$s, $u, $e]
        //         case GRANTPERM : r_grantPermission[$s, $e, $p]
        //         case REVOKEPERM : r_revokePermission[$s, $e, $p]
        //         case GRANTCONTROL : r_grantControl[$s, $e]
        //     endswitch
        // endlet
    	choose $s in Entity, $e in Entity, $p in Permission, $o in Operation with $s != $e do
            // par
                switch $o
                    case GRANTPERM : r_grantPermission[$s, $e, $p]
                    case REVOKEPERM : r_revokePermission[$s, $e, $p]
                    case GRANTCONTROL : r_grantControl[$s, $e]
                endswitch
                // mSender := $s
                // mUser := $u
                // mEntity := $e
                // mPermission := $p
                // mOperation := $o
            // endpar
        
        

        




default init s0:

     function controlledBy ($owner in Entity) = 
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
    

     function hasPermission ($e in Entity, $p in Permission) =
		switch $e
		    case worker : 
		        false
		    case freelancer : 
		        false
		    case host : 
		        false
		    case ddmo_member : 
		        // switch $p
//		            case supply_service : true
		            // case propose_task_delegation : true
//		            case execute_task : true
//		            case share_task : true
		            // case request_ddmo_change : true
//		            case report_task_unaccomplishment : true
		            // otherwise false
		        // endswitch
				false
		    case magister : 
//		        switch $p
//		            case block_user : true
//		            case trigger_dispute_resolution : true
//		            case oversee_dispute : true
//		            case resolve_dispute : true
//		            otherwise false
//		        endswitch
				false
		    case ddmo_board_member : 
		        false
		    case institutional_representative : 
//		        switch $p
//		            case access_data : true
//		            otherwise false
//		        endswitch
				false
		    case student : 
//		        switch $p
//		            case access_data : true
//		            otherwise false
//		        endswitch
				false
		    case analyst : 
//		        switch $p
//		            case access_data : true
//		            otherwise false
//		        endswitch
				false
		    case mentor : 
//		        switch $p
//		            case approve_ai_recommendations : true
//		            case approve_kyb : true
//		            otherwise false
//		        endswitch
				false
		    case ddmo_council : 
		        switch $p
//		            case update_destination_portal : true
		            case update_duration_user_block : true
//		            case update_number_council_partecipants : true
//		            case suspend_ddmo : true
		            // case liquidate_ddmo : true
//		            case merge_ddmo : true
		            otherwise false
		        endswitch
                // false
		    otherwise false
		endswitch
		
	function aggregationRelation ($e in Entity) =
        switch $e
            case worker : ddmo_member
            case freelancer : ddmo_member
            case host : ddmo_member
            case student : ddmo_member
            case analyst : ddmo_member
            case ddmo_member : ddmo_board_member
            case magister : ddmo_board_member
            case institutional_representative : ddmo_board_member
            case mentor : ddmo_board_member
        endswitch
        
    function type ($e in Entity) =
         switch $e
             case ddmo_council : COMMITTEE
             otherwise ROLE
         endswitch
