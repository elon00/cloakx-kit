import LeanVerify.Transitions
namespace LeanVerify
def cloakx_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= cloakx_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
