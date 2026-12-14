import Langlands.BaseChange.Unitary.PrincipalSeriesTwistSummand
import Langlands.BaseChange.Unitary.SimilitudeCyclicGrading
import Langlands.Analysis.Local.ModularCharacterRegularityProof
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction

/-! # Unimodularity and unitary principal series of standard Levi subgroups -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries MeasureTheory.Measure Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm
open scoped Pointwise

namespace PrincipalSeries.BorelData

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {B : BorelData G}

/-- An automorphism inverting the torus forces unimodularity under the Iwasawa and
compact exhaustion assumptions. -/
theorem IsIwasawa.modularCharacter_eq_one (hB : B.IsIwasawa)
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (θ : G ≃ₜ* G) (hθ : ∀ t ∈ B.borel.M, θ t = t⁻¹) (g : G) : modularCharacter g = 1 := by
  obtain ⟨k,hk,hgk⟩ := hB.exists_mul_mem g
  have hk1 : modularCharacter k = 1 :=
    Langlands.Haar.modularCharacter_eq_one_of_mem_compactOpen B.level.openSubgroup B.level.isCompact hk
  have h : g * k ∈ (B.borel.M : Set G) * (B.borel.U : Set G) := by
    rw [← B.borel.product_eq]
    exact hgk
  obtain ⟨t, ht, v, hv, he⟩ := h
  have ht1 : modularCharacter t = 1 := by
    have hi := Aubert.General.modularCharacter_continuousMulEquiv θ t
    rw [hθ t ht] at hi
    have hs : modularCharacter t ^ 2 = 1 := calc
      _ = modularCharacter t⁻¹ * modularCharacter t := by rw [hi, sq]
      _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp hs
  have hv1 : modularCharacter v = 1 := by
    let vU : B.borel.U := ⟨v,hv⟩
    obtain ⟨K,hK,hmem⟩ := hU {vU} isCompact_singleton
    exact Langlands.Haar.modularCharacter_eq_one_of_mem_compact (K.map B.borel.U.subtype)
      (hK.image continuous_subtype_val) ⟨vU, hmem (Set.mem_singleton vU), rfl⟩
  have hm : modularCharacter (g * k) = 1 := by rw [← he, map_mul, ht1, hv1, mul_one]
  rwa [map_mul, hk1, mul_one] at hm

end PrincipalSeries.BorelData

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- The componentwise inverse transpose on a standard Levi subgroup. -/
def standardLeviInverseTranspose (P : StandardLeviShape C.unitary) :
    C.standardLevi P ≃ₜ* C.standardLevi P :=
  Aubert.General.GroupTransport.subgroupEquiv C.inverseTransposeContinuousAut
    (C.mem_standardLevi_iff_inverseTransposeFun P)

theorem standardLevi_unitarySemisimple (h2 : IsUnit (2 : S)) (P : StandardLeviShape C.unitary) :
    (C.standardLeviPrincipalSeriesBorel P).UnitarySemisimple := by
  have := C.compactSpace_leftQuotient_standardLevi P
  have : SecondCountableTopology C.G := C.secondCountableTopology
  have : SecondCountableTopology (C.standardLevi P) := TopologicalSpace.Subtype.secondCountableTopology _
  let X := C.standardLeviMatrixModel h2 P
  have hU := C.standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 P
  refine (C.standardLeviPrincipalSeriesBorel P).semisimple_principalSeries_of_unitary
    ((C.standardLeviPrincipalSeriesBorel_isIwasawa h2 P).modularCharacter_eq_one hU
      (C.standardLeviInverseTranspose P) ?_) ?_ (C.continuous_standardLeviPrincipalSeriesBorel_projection h2 P) hU
  · intro t ht
    apply X.injective
    funext w
    rw [map_inv, Pi.inv_apply]
    exact (congrFun (C.toPi_inverseTransposeFun t.val) w).trans
      (inverseTranspose_of_isDiag ((X.mem_M_iff t).mp ht w))
  · intro x y
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp (X.M_le_centralizer y.2) x x.2)

end SimilitudeModel

end Langlands.BaseChange.Unitary
