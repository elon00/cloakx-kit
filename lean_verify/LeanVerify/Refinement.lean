import LeanVerify.Correctness
namespace LeanVerify
def cloakx_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (cloakx_kitMint cloakx_kitInit 2 (2 * cloakx_kitUnitCostWei)).isSome = true := by decide
example : cloakx_kitMint { cloakx_kitInit with locked := 2 } 1 cloakx_kitUnitCostWei = none := by decide
example : cloakx_kitAcceptOwner cloakx_kitInit 0 = none := by decide
end LeanVerify
