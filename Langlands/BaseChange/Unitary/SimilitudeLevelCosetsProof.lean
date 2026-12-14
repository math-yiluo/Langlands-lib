import Langlands.BaseChange.Unitary.SimilitudeLevelCosets
import Langlands.BaseChange.Unitary.SimilitudeUnitStableSumProof
import Langlands.TraceFormula.RestrictedTensor.Tail
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding
import Langlands.Global.AdelicGroupPolish

/-! Lift a compact part of a closed orbit and project the conjugators. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- The compact set of lifts works simultaneously at all but finitely many places. -/
theorem similitudeLevelCosets : SimilitudeLevelCosets := by
  classical
  intro k _ _ G _ _ S U
  let A := AdelicGroupPoints k G
  let J := {x : FiniteAdelicGroupPoints k G | ∀ v, finiteTensorProjection k G v x ∈ U.level v}
  have hpt := (similitudeUnitStableSum k G U).1
  have hu (K : Set A) (hK : IsCompact K) :
      ∀ᶠ v in cofinite, ∀ x ∈ K, atPlace k G (.inr v) x ∈ U.level v := by
    let W := fun x : A => {z : A | finite k G (x⁻¹ * z) ∈ J}
    have ho (x) : IsOpen (W x) := U.openProduct.preimage
      ((finite k G).continuous.comp (continuous_const.mul continuous_id))
    have hc : K ⊆ ⋃ x, W x := by
      intro x _
      refine Set.mem_iUnion.mpr ⟨x, ?_⟩
      change finite k G (x⁻¹ * x) ∈ J
      rw [inv_mul_cancel, map_one]
      intro v
      rw [map_one]
      exact (U.level v).one_mem
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover W ho hc
    have hall : ∀ᶠ v in cofinite, ∀ x ∈ s, atPlace k G (.inr v) x ∈ U.level v :=
      (eventually_all_finset s).mpr fun x _ => hpt x
    filter_upwards [hall] with v hv
    intro z hz
    obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.mp (hs hz)
    have ha := h v
    rw [finiteTensorProjection_finite, map_mul, map_inv] at ha
    have hm := (U.level v).mul_mem (hv x hx) ha
    rw [mul_inv_cancel_left] at hm
    exact hm
  refine ⟨hu, ?_⟩
  intro τ y hy
  let θ := adelicAut k τ
  let C := twistedCentralizer θ y
  let K := (fun z => pair k G 1 z * y) '' J
  have hK : IsCompact K := U.compactProduct.image
    (((continuous_pair k G).comp (continuous_const.prodMk continuous_id)).mul continuous_const)
  have horb := isClosedEmbedding_twistedOrbitFunction_id θ θ.continuous y hy
  have hπ := leftQuotient_isOpenQuotientMap C
  obtain ⟨L, hL, hlift⟩ := exists_isCompact_subset_image_of_isOpenMap hπ.isOpenMap hπ.surjective
    (horb.isCompact_preimage hK)
  filter_upwards [hpt y, hu L hL] with v hv hLv
  refine ⟨hv, ?_⟩
  intro x hx
  let X := ofPlace k G (.inr v) x
  let Z := twistedConj θ X y * y⁻¹
  have hoff (i : Place k) (hi : i ≠ .inr v) : atPlace k G i Z = 1 := by
    simp only [Z, X, θ, twistedConj_apply, map_mul, map_inv, adelicAut_apply, atPlace_map,
      atPlace_ofPlace_of_ne k G (.inr v) i hi, map_one, inv_one, one_mul, mul_one, mul_inv_cancel]
  have hinf : infinite k G Z = 1 :=
    (RestrictedTensor.infinite_eq_one_iff _).mpr fun w => hoff (.inl w) (by simp)
  have hfin : finite k G Z ∈ J := by
    intro w
    rw [finiteTensorProjection_finite]
    by_cases hw : w = v
    · subst w
      simp only [Z, X, θ, twistedConj_apply, map_mul, map_inv, adelicAut_apply, atPlace_map,
        atPlace_ofPlace_same]
      exact (U.level v).mul_mem hx ((U.level v).inv_mem hv)
    · rw [hoff _ (by simpa using hw)]
      exact (U.level w).one_mem
  have hmem : twistedConj θ X y ∈ K := by
    refine ⟨finite k G Z, hfin, ?_⟩
    change pair k G 1 (finite k G Z) * y = _
    rw [← hinf, pair_projections]
    exact inv_mul_cancel_right _ _
  obtain ⟨z, hz, he⟩ := hlift (show leftQuotientMap C X ∈ twistedOrbitFunction θ y id ⁻¹' K
    from hmem)
  have hrel : (QuotientGroup.rightRel C).r z X := Quotient.exact he
  rw [QuotientGroup.rightRel_apply] at hrel
  refine ⟨atPlace k G (.inr v) (X * z⁻¹), ?_, atPlace k G (.inr v) z, hLv z hz, ?_⟩
  · have hc := congrArg (atPlace k G (.inr v)) ((mem_twistedCentralizer θ y _).mp hrel)
    rw [map_mul, map_mul, map_inv, show θ = adelicAut k τ from rfl, adelicAut_apply,
      atPlace_map] at hc
    exact hc
  · rw [← map_mul, inv_mul_cancel_right, atPlace_ofPlace_same]

end Langlands.BaseChange.Unitary
