import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrdinaryWindow
import Langlands.Covering.KazhdanPatterson.CoverQuasicuspidalCoefficients
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Compact coefficients in a degree window and their constant terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Langlands.KazhdanPatterson

open MeasureTheory BaseChange

variable {E : Type} [Group E] [TopologicalSpace E] {V : Type} [AddCommGroup V] [Module ℂ V]
  (o : E →* Multiplicative ℤ) (k : ℕ) (π : Representation ℂ E V) (ℓ : SmoothDual π) (v : V)

/-- The forward matrix coefficient restricted to degrees in `[0,k)`. -/
def kpWindowCoefficient : E → ℂ :=
  (degreeWindow o k 0).indicator (fun g => ℓ.val (π g v))

variable [IsTopologicalGroup E]
  (ho : Continuous fun g => (o g).toAdd) (hπ : IsSmooth π)
  (hc : HasCompactSmoothDualCoefficients (π.comp o.ker.subtype))

include ho hπ in
theorem isLocallyConstant_kpWindowCoefficient : IsLocallyConstant (kpWindowCoefficient o k π ℓ v) := by
  classical
  have hd : IsLocallyConstant fun g => (o g).toAdd :=
    (IsLocallyConstant.of_discrete (id : ℤ → ℤ)).comp_continuous ho
  have heq : kpWindowCoefficient o k π ℓ v = fun g =>
      if 0 ≤ (o g).toAdd ∧ (o g).toAdd < 0 + k then ℓ.val (π g v) else 0 := by
    funext g
    simp only [kpWindowCoefficient, degreeWindow, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [heq]
  exact hd.comp₂ (matrixCoefficient_isLocallyConstant π ℓ.val v (hπ v))
    (fun (j : ℤ) (c : ℂ) => if 0 ≤ j ∧ j < 0 + k then c else 0)


include hc in
theorem hasCompactSupport_kpWindowCoefficient : HasCompactSupport (kpWindowCoefficient o k π ℓ v) := by
  classical
  have hℓ : IsSmoothVector (Representation.dual (π.comp o.ker.subtype)) ℓ.val :=
    isSmoothVector_comp (ρ := π.dual) o.ker.subtype continuous_subtype_val ℓ.property
  have hfibre (j : ℤ) : ∃ K : Set E, IsCompact K ∧
      ∀ g, (o g).toAdd = j → ℓ.val (π g v) ≠ 0 → g ∈ K := by
    by_cases hj : ∃ t, (o t).toAdd = j
    · obtain ⟨t, ht⟩ := hj
      let f := matrixCoefficient (π.comp o.ker.subtype) ℓ.val (π t v)
      have hf : HasCompactSupport f := hc _ _ hℓ
      refine ⟨(fun u : o.ker => u.val * t) '' tsupport f,
        hf.image (continuous_subtype_val.mul continuous_const), ?_⟩
      intro g hg hne
      have hgt : o g = o t := Multiplicative.toAdd.injective (hg.trans ht.symm)
      have hm : g * t⁻¹ ∈ o.ker := by simp [MonoidHom.mem_ker, hgt]
      refine ⟨⟨g * t⁻¹, hm⟩, subset_tsupport _ ?_, inv_mul_cancel_right _ _⟩
      change ℓ.val (π (g * t⁻¹) (π t v)) ≠ 0
      rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
    · exact ⟨∅, isCompact_empty, fun g hg => (hj ⟨g, hg⟩).elim⟩
  choose K hK hmem using hfibre
  refine HasCompactSupport.intro ((Set.finite_Ico (0 : ℤ) (0 + k)).isCompact_biUnion
    (fun j _ => hK j)) ?_
  intro g hg
  by_cases hw : g ∈ degreeWindow o k 0
  · rw [kpWindowCoefficient, Set.indicator_of_mem hw]
    exact Classical.byContradiction fun h => hg (Set.mem_iUnion₂.mpr ⟨_, hw, hmem _ g rfl h⟩)
  · exact Set.indicator_of_notMem hw _

variable (N : Subgroup E) [MeasurableSpace N] [BorelSpace N] (μ : Measure N)
  [μ.IsHaarMeasure] (hN : IsClosed (N : Set E))

include ho hπ hc hN in
theorem integrable_kpWindowCoefficient (x y : E) :
    Integrable (fun u : N => kpWindowCoefficient o k π ℓ v (x * u.val * y)) μ := by
  let t := (Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)
  have ht : Topology.IsClosedEmbedding (fun u : N => t u.val) :=
    t.isClosedEmbedding.comp hN.isClosedEmbedding_subtypeVal
  exact ((isLocallyConstant_kpWindowCoefficient o k π ℓ v ho hπ).continuous.comp
    ht.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_kpWindowCoefficient o k π ℓ v hc).comp_isClosedEmbedding ht)

include ho hπ hc hN in
theorem integral_kpWindowCoefficient_eq_zero [μ.IsMulRightInvariant] (hker : N ≤ o.ker)
    [Subsingleton (Jacquet.Coinvariants π N)] (x y : E) :
    ∫ u : N, kpWindowCoefficient o k π ℓ v (x * u.val * y) ∂μ = 0 := by
  have hiff (u : N) : x * u.val * y ∈ degreeWindow o k 0 ↔ x * y ∈ degreeWindow o k 0 := by
    simp only [degreeWindow, Set.mem_ofPred_eq, map_mul, MonoidHom.mem_ker.mp (hker u.property),
      mul_one]
  by_cases hw : x * y ∈ degreeWindow o k 0
  swap
  · simp only [kpWindowCoefficient, Set.indicator_of_notMem (mt (hiff _).mp hw), integral_zero]
  have heq (w : V) (u : N) : kpWindowCoefficient o k π ℓ w (x * u.val * y) =
      ℓ.val (π (x * u.val) (π y w)) := by
    rw [kpWindowCoefficient, Set.indicator_of_mem ((hiff u).mpr hw), map_mul, Module.End.mul_apply]
  simp only [heq]
  have hint (w : V) : Integrable (fun u : N => ℓ.val (π (x * u.val) w)) μ := by
    have h := integrable_kpWindowCoefficient o k π ℓ (π y⁻¹ w) ho hπ hc N μ hN x y
    simp only [heq, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply] at h
    exact h
  let L : V →ₗ[ℂ] ℂ :=
    { toFun w := ∫ u : N, ℓ.val (π (x * u.val) w) ∂μ
      map_add' w z := by simp only [map_add, integral_add (hint w) (hint z)]
      map_smul' c w := by
        simp only [map_smul, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul c (fun u : N => ℓ.val (π (x * u.val) w)) }
  have hL (a : N) : L ∘ₗ π a = L := by
    ext w
    change (∫ u : N, ℓ.val (π (x * u.val) (π a.val w)) ∂μ) = _
    simp only [← Module.End.mul_apply, ← map_mul, mul_assoc]
    exact integral_mul_right_eq_self (μ := μ) (fun u : N => ℓ.val (π (x * u.val) w)) a
  have h := Jacquet.lift_mk π N L hL (π y v)
  rw [Subsingleton.elim (Jacquet.mk π N (π y v)) 0, map_zero] at h
  exact h.symm

end Langlands.KazhdanPatterson
