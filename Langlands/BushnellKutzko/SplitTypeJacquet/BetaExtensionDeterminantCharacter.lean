import Langlands.BushnellKutzko.SimpleCharacterTransferComparison
import Langlands.BushnellKutzko.SplitTypeJacquet.CongruenceTwist
import Langlands.BushnellKutzko.SplitTypeJacquet.ProductQuotient
import Langlands.BushnellKutzko.SplitTypeJacquet.ResidueDeterminant

/-! # Comparing beta-extensions by residue determinant characters -/

noncomputable section

open ValuativeRel IsLocalRing

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uV uW uX uY uD

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {D : Type uD} [Group D]
  {V : Type uV} [AddCommGroup V] [Module F V]

local notation "J[" s "," q "]" => simpleJ (Stratum.chain s) (Stratum.n s) (Stratum.b s)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "J₁[" s "," q "]" => simpleJGroup (Stratum.chain s) (Stratum.n s) (Stratum.b s)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "H₁[" s "," q "]" => simpleHGroup (Stratum.chain s) (Stratum.n s) (Stratum.b s)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "E[" s "]" => elementAlgebra (Stratum.b s)

variable {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {X : Type uX} [AddCommGroup X] [Module ℂ X]
  {Y : Type uY} [AddCommGroup Y] [Module ℂ Y]

private def characterTensorEquivTwist {G : Type*} [Group G] {H : Subgroup G}
    (χ : H →* ℂˣ) (κ : Representation ℂ H W) :
    (κ.tprod (characterRepresentation χ)).Equiv (Langlands.twist χ κ) :=
  Representation.Equiv.mk (TensorProduct.rid ℂ W) (fun g => by
    apply TensorProduct.ext'
    intro w z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
      TensorProduct.map_tmul, characterRepresentation_apply, TensorProduct.rid_tmul,
      Langlands.twist, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply]
    rw [map_smul, smul_smul, mul_comm])

/-- The classification of beta-extensions compares two extensions by a scalar twist
through any residue determinant on `J`. -/
theorem exists_equiv_twist_of_betaExtension
    (hV : BetaExtensionStatement.{uF, uV, uW, uX, uY})
    (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
    {δ : J[S,q] →* D} (hδ : IsSimpleJResidueDeterminant S hs q δ)
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (θ : H₁[S,q] →* ℂˣ) (hθ : θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail 0)
    (η : Representation ℂ J₁[S,q] W) (hη : IsHeisenbergRepresentation S.chain S.n S.b q.tail θ η)
    (κ : Representation ℂ J[S,q] X) (hκ : IsBetaExtension S.chain S.n S.b q.tail η κ)
    (κ' : Representation ℂ J[S,q] Y) (hκ' : IsBetaExtension S.chain S.n S.b q.tail η κ') :
    ∃ χ : D →* ℂˣ, Nonempty (κ'.Equiv (Langlands.twist (χ.comp δ) κ)) := by
  let : FiniteDimensional ℂ Y := hκ'.1
  have hirr := isIrreducible_of_betaExtension S q hη κ' hκ'
  obtain ⟨ξ, hξ₁, hξB, ⟨eκ⟩⟩ :=
    ((hV F V ψF hψ S hr hs q θ hθ W η hη).2 X κ hκ Y κ' hκ'.2.1 hirr).1 hκ'
  let : Field E[S] := hs.1.1.fst.toField
  let : FiniteDimensional F E[S] := S.chain.finiteDimensional_subfield E[S]
  let := subfieldIntegers_isDiscreteValuationRing F E[S]
  obtain ⟨e, he⟩ := hδ.2
  obtain ⟨χ, hχ⟩ := hξB
  let χD := χ.comp e.symm.toMonoidHom
  have hgen : J[S,q] ≤ (ξ.eqLocus (χD.comp δ)).map J[S,q].subtype := by
    apply le_trans (simpleJ_eq_sup S hr hs q).le
    refine sup_le ?_ ?_
    · intro g hg
      have hg' : g ∈ (relativeEndUnits (F := F) (V := V) E[S]).range := by
        rw [relativeEndUnits_range_eq_centralizer S.b hs.1.1.fst]
        exact hg.1
      obtain ⟨x, rfl⟩ := hg'
      obtain ⟨a, ha, hdet⟩ := he x hg
      let j : J[S,q] := ⟨relativeEndUnits E[S] x, relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail hg⟩
      refine ⟨j, ?_, rfl⟩
      change ξ j = χD (δ j)
      rw [hχ x hg a ha, show δ j = _ from hdet]
      simp [χD]
    · intro g hg
      let j : J[S,q] := ⟨g, simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail hg⟩
      refine ⟨j, ?_, rfl⟩
      change ξ j = χD (δ j)
      rw [hξ₁ j hg, hδ.1 j hg, map_one]
  have hξ : ξ = χD.comp δ := MonoidHom.ext fun j => by
    obtain ⟨k, hk, hkj⟩ := hgen j.property
    have hkj' : k = j := Subtype.ext hkj
    exact hkj' ▸ hk
  refine ⟨χD, ?_⟩
  rw [← hξ]
  exact ⟨eκ.trans (characterTensorEquivTwist ξ κ)⟩

variable {n : ℕ}

local notation "V₀" => (Fin n → F)

set_option maxHeartbeats 600000 in
/-- A scalar twist by a character through the residue determinant is again a
beta-extension of the original Heisenberg representation. -/
theorem isBetaExtension_twist_residueDeterminant
    (hV : BetaExtensionStatement.{uF, uF, uW, uX, uX})
    (S : Stratum 𝒪[F] F V₀) (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)
    {δ : J[S,q] →* D} (hδ : IsSimpleJResidueDeterminant S hs q δ)
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (θ : H₁[S,q] →* ℂˣ) (hθ : θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail 0)
    (η : Representation ℂ J₁[S,q] W) (hη : IsHeisenbergRepresentation S.chain S.n S.b q.tail θ η)
    (κ : Representation ℂ J[S,q] X) (hκ : IsBetaExtension S.chain S.n S.b q.tail η κ)
    (χ : D →* ℂˣ) :
    IsBetaExtension S.chain S.n S.b q.tail η (Langlands.twist (χ.comp δ) κ) := by
  let : FiniteDimensional ℂ X := hκ.1
  let ξ := χ.comp δ
  have hξ₁ (j : J[S,q]) (hj : j.val ∈ J₁[S,q]) : ξ j = 1 := by
    change χ (δ j) = 1
    rw [hδ.1 j hj, map_one]
  have hsmooth := isSmoothRepresentation_twist_of_trivial_simpleJOne S hr hs q κ hκ.2.1 ξ hξ₁
  have hirr := (Langlands.isIrreducible_twist_iff ξ κ).2
    (isIrreducible_of_betaExtension S q hη κ hκ)
  apply ((hV F V₀ ψF hψ S hr hs q θ hθ W η hη).2 X κ hκ X
    (Langlands.twist ξ κ) hsmooth hirr).2
  refine ⟨ξ, hξ₁, ?_, ⟨(characterTensorEquivTwist ξ κ).symm⟩⟩
  let : Field E[S] := hs.1.1.fst.toField
  let : FiniteDimensional F E[S] := S.chain.finiteDimensional_subfield E[S]
  let := subfieldIntegers_isDiscreteValuationRing F E[S]
  obtain ⟨e, he⟩ := hδ.2
  refine ⟨χ.comp e.toMonoidHom, fun x hx a ha => ?_⟩
  obtain ⟨b, hb, hdet⟩ := he x hx
  have hab : b = a := Units.ext (Subtype.ext (hb.trans ha.symm))
  exact congrArg χ (hab ▸ hdet)

/-- The determinant form of the beta-extension classification for matrix-coordinate
strata, with both extensions in the same carrier universe. -/
def BetaExtensionDeterminantComparisonStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (ψF : AddChar F ℂ), IsBKAdditiveCharacter ψF →
    ∀ (S : Stratum 𝒪[F] F (Fin n → F)), S.r = 0 → ∀ (hs : S.IsSimple) (q : S.DefiningSequenceChoice),
    ∀ (D : Type uD) [Group D] (δ : J[S,q] →* D), IsSimpleJResidueDeterminant S hs q δ →
    ∀ θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail 0,
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W] (η : Representation ℂ J₁[S,q] W),
    IsHeisenbergRepresentation S.chain S.n S.b q.tail θ η →
    ∀ (X : Type uX) [AddCommGroup X] [Module ℂ X] (κ : Representation ℂ J[S,q] X),
    IsBetaExtension S.chain S.n S.b q.tail η κ →
    (∀ (Y : Type uX) [AddCommGroup Y] [Module ℂ Y] (κ' : Representation ℂ J[S,q] Y),
      IsBetaExtension S.chain S.n S.b q.tail η κ' →
      ∃ χ : D →* ℂˣ, Nonempty (κ'.Equiv (Langlands.twist (χ.comp δ) κ))) ∧
    ∀ χ : D →* ℂˣ, IsBetaExtension S.chain S.n S.b q.tail η (Langlands.twist (χ.comp δ) κ)

/-- Rewrite the classification clause of BK93 (5.2.2)(ii) in terms of a
given residue determinant on `J`. -/
theorem betaExtensionDeterminantComparison_of
    (hV : BetaExtensionStatement.{uF, uF, uW, uX, uX}) :
    BetaExtensionDeterminantComparisonStatement.{uF, uW, uX, uD} := by
  intro F _ _ _ _ n ψF hψ S hr hs q D _ δ hδ θ hθ W _ _ η hη X _ _ κ hκ
  refine ⟨?_, isBetaExtension_twist_residueDeterminant hV S hr hs q hδ ψF hψ θ hθ η hη κ hκ⟩
  intro Y _ _ κ' hκ'
  exact exists_equiv_twist_of_betaExtension hV S hr hs q hδ ψF hψ θ hθ η hη κ hκ κ' hκ'

end Langlands.BushnellKutzko.SplitTypeJacquet
