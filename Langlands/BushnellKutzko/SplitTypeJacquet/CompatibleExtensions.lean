import Langlands.BushnellKutzko.HeisenbergRepresentationStatement
import Langlands.BushnellKutzko.NestedBetaExtensionInductionStatement
import Langlands.BushnellKutzko.NestedBetaExtensionTransferStatement
import Langlands.BushnellKutzko.SimpleCharacterTransferComparison
import Langlands.BushnellKutzko.SimpleCharacterTransferStatement

/-! # Depth-zero transfer and compatible extensions along nested orders -/

noncomputable section

open Representation ValuativeRel

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uV uW₁ uW₂ uX

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "J[" s "," q "]" => simpleJ (Stratum.chain s) (Stratum.n s) (Stratum.b s)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "J₁[" s "," q "]" => simpleJGroup (Stratum.chain s) (Stratum.n s) (Stratum.b s)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "H₁[" s "," q "]" => simpleHGroup (Stratum.chain s) (Stratum.n s) (Stratum.b s)
  (Stratum.DefiningSequenceChoice.tail q) 1

/-- Transfer at depth zero and choose a Heisenberg representation over the transferred
character. The agreement on the intersection holds in either direction. -/
theorem exists_heisenberg_of_depthZeroTransfer (htransfer : SimpleCharacterTransferStatement.{uF, uV})
    (hHeis : HeisenbergRepresentationStatement.{uF, uV, 0, 0, 0})
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S T : Stratum 𝒪[F] F V) (hb : S.b = T.b) (hrS : S.r = 0) (hrT : T.r = 0)
    (hS : S.IsSimple) (hT : T.IsSimple) (qS : S.DefiningSequenceChoice) (qT : T.DefiningSequenceChoice)
    (θ : H₁[S,qS] →* ℂˣ) (hθ : θ ∈ simpleCharacters ψF S.chain S.n S.b qS.tail 0) :
    ∃ θ' : H₁[T,qT] →* ℂˣ, θ' ∈ simpleCharacters ψF T.chain T.n T.b qT.tail 0 ∧
      characterAgreesOn (H₁[S,qS] ⊓ H₁[T,qT]) θ θ' (fun _ => 1) ∧
      characterAgreesOn (H₁[T,qT] ⊓ H₁[S,qS]) θ' θ (fun _ => 1) ∧
      ∃ (d : ℕ) (η' : Representation ℂ J₁[T,qT] (Fin d → ℂ)),
        IsHeisenbergRepresentation T.chain T.n T.b qT.tail θ' η' := by
  obtain ⟨θ', ⟨hθ', hst⟩, -⟩ := htransfer F V ψF hψ S T 0 0 hb hrS hrT hS hT qS qT
    (by simp) θ hθ
  refine ⟨θ', hθ', hst, ?_, (hHeis F V ψF hψ T hrT hT qT θ' hθ').1⟩
  rw [characterAgreesOn_inf_iff] at hst ⊢
  exact fun x hxT hxS => (hst x hxS hxT).symm

variable {W₁ : Type uW₁} [AddCommGroup W₁] [Module ℂ W₁]
  {W₂ : Type uW₂} [AddCommGroup W₂] [Module ℂ W₂] {X : Type uX} [AddCommGroup X] [Module ℂ X]

/-- The nested-order induction and transfer assertions give a `β`-extension on the finer
stratum with the coinduction equivalence for its common overgroup. -/
theorem exists_compatibleBetaExtension
    (hind : NestedBetaExtensionInductionStatement.{uF, uV, uW₁, uW₂, uX})
    (hbeta : NestedBetaExtensionTransferStatement.{uF, uV, uW₁, uW₂, uX, uW₂})
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (M S : Stratum 𝒪[F] F V) (hb : S.b = M.b) (hrM : M.r = 0) (hrS : S.r = 0)
    (hM : M.IsSimple) (hS : S.IsSimple) (hnest : ∀ i : ℤ, ∃ j : ℤ, S.chain.lattice j = M.chain.lattice i)
    (qM : M.DefiningSequenceChoice) (qS : S.DefiningSequenceChoice)
    (θM : H₁[M,qM] →* ℂˣ) (hθM : θM ∈ simpleCharacters ψF M.chain M.n M.b qM.tail 0)
    (θS : H₁[S,qS] →* ℂˣ) (hθS : θS ∈ simpleCharacters ψF S.chain S.n S.b qS.tail 0)
    (hagree : characterAgreesOn (H₁[M,qM] ⊓ H₁[S,qS]) θM θS (fun _ => 1))
    (ηM : Representation ℂ J₁[M,qM] W₁) (hηM : IsHeisenbergRepresentation M.chain M.n M.b qM.tail θM ηM)
    (ηS : Representation ℂ J₁[S,qS] W₂) (hηS : IsHeisenbergRepresentation S.chain S.n S.b qS.tail θS ηS)
    (κM : Representation ℂ J[M,qM] X) (hκM : IsBetaExtension M.chain M.n M.b qM.tail ηM κM) :
    let B := relativeUnitFiltration S.chain M.b 0
    let P := B ⊔ J₁[M,qM]
    let Γ := B ⊔ S.chain.unitFiltration 1
    ∃ κS : Representation ℂ J[S,qS] W₂, IsBetaExtension S.chain S.n S.b qS.tail ηS κS ∧
      ∀ (hPJ : P ≤ J[M,qM]) (hPΓ : P ≤ Γ) (hJΓ : J[S,qS] ≤ Γ),
        Nonempty (Representation.Equiv
          (Representation.coind (P.subgroupOf Γ).subtype
            ((κM.comp (Subgroup.inclusion hPJ)).comp (Subgroup.subgroupOfEquivOfLe hPΓ).toMonoidHom))
          (Representation.coind ((J[S,qS]).subgroupOf Γ).subtype
            (κS.comp (Subgroup.subgroupOfEquivOfLe hJΓ).toMonoidHom))) := by
  obtain ⟨κS, hrestrict, hcoind⟩ := hind F V ψF hψ M S hb hrM hrS hM hS hnest qM qS θM hθM θS hθS
    hagree W₁ ηM hηM W₂ ηS hηS X κM hκM
  have he := hbeta F V ψF hψ M S hb hrM hrS hM hS hnest qM qS θS hθS W₂ ηS hηS W₁ ηM X κM hκM
    W₂ κS ⟨hrestrict ▸ Representation.Equiv.refl _⟩ hcoind
  exact ⟨κS, he, hcoind⟩

end Langlands.BushnellKutzko.SplitTypeJacquet
