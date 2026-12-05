import LeanVerify.Invariants
namespace LeanVerify
theorem cloakx_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : cloakx_kitMint st amt val = none := by
  simp [cloakx_kitMint, hLock]

theorem cloakx_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * cloakx_kitUnitCostWei) : cloakx_kitMint st amt val = none := by
  unfold cloakx_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem cloakx_kit_zero_owner_rejected (st : ContractState) :
    cloakx_kitAcceptOwner st 0 = none := by
  simp [cloakx_kitAcceptOwner]
end LeanVerify
