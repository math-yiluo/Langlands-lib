import Langlands.Stabilization.Descent.TamagawaProduct
import Langlands.Analysis.Local.FiniteCylinderHaar

/-! # Integral volume from comparison of Haar measures on cylinders -/

open MeasureTheory RestrictedProduct Set Filter
open scoped ENNReal

namespace Langlands.Stabilization.Descent
namespace Tamagawa

variable {ι : Type*} {J : ι → Type*} [∀ i, CommGroup (J i)] (K : ∀ i, Subgroup (J i))

private theorem lift_finite (W : Finset ι) (a : ∀ i : W, J i) :
    ∃ x : Πʳ i, [J i, K i], (∀ i : W, x i = a i) ∧ ∀ i ∉ W, x i ∈ K i := by
  classical
  let b : ∀ i, J i := fun i => if h : i ∈ W then a ⟨i, h⟩ else 1
  have hb : ∀ i ∉ W, b i ∈ K i := fun i hi => by simp [b, hi]
  have h : ∀ᶠ i in cofinite, b i ∈ K i := by
    apply eventually_cofinite.mpr
    exact W.finite_toSet.subset fun i hi => by_contra fun h => hi (hb i h)
  exact ⟨⟨b, h⟩, fun i => show b i = a i by simp [b, i.property], hb⟩

variable [∀ i, Finite (J i)] [∀ i, TopologicalSpace (J i)] [∀ i, DiscreteTopology (J i)]

omit [∀ i, DiscreteTopology (J i)] in
private theorem base_compact : IsCompact {x : Πʳ i, [J i, K i] | ∀ i, x i ∈ K i} := by
  have h : IsCompact (range (structureMap J (fun i => (K i : Set (J i))) cofinite)) :=
    isCompact_range isEmbedding_structureMap.continuous
  rw [range_structureMap] at h
  exact h

omit [∀ i, Finite (J i)] in
private theorem integral_open (W : Finset ι) :
    IsOpen (integralSubgroup K W : Set (Πʳ i, [J i, K i])) := by
  have he : (integralSubgroup K W : Set (Πʳ i, [J i, K i])) =
      {x | ∀ i, x i ∈ K i} ∩ (⋂ i ∈ W, {x | x i = 1}) := by
    ext x
    simp [integralSubgroup]
  rw [he]
  refine (isOpen_forall_mem fun i => isOpen_discrete (K i : Set (J i))).inter ?_
  exact isOpen_biInter_finset fun i _ =>
    (isOpen_discrete ({1} : Set (J i))).preimage (continuous_eval i)

end Tamagawa

open Tamagawa

theorem tamagawaProduct : TamagawaProductStatement := by
  classical
  intro ι J C _ _ _ _ _ _ _ _ K ν _ _ _ μ _ V hpt hunit hbase W hVW
  let A := Πʳ i, [J i, K i]
  let B : Set A := {x | ∀ i, x i ∈ K i}
  have hnorm : μ B = ∏ i ∈ W, ν i (K i) :=
    hbase.trans (Finset.prod_subset hVW fun i _ hi => hunit i hi)
  have hB : IsCompact B := base_compact K
  have ho : IsOpen B := isOpen_forall_mem fun i => isOpen_discrete (K i : Set (J i))
  have ho' := integral_open K W
  have : Fact (∀ i, IsOpen (K i : Set (J i))) := ⟨fun _ => isOpen_discrete _⟩
  refine ⟨hnorm, hB.of_isClosed_subset ((integralSubgroup K W).isClosed_of_isOpen ho')
    (fun _ hx => hx.1), ho', ?_⟩
  let f : ∀ i, A →ₜ* J i := fun i =>
    { toMonoidHom := evalMonoidHom J i, continuous_toFun := continuous_eval i }
  let U : ∀ i, Set (J i) := fun i => if i ∈ W then {1} else K i
  have hU : {x : A | ∀ i, f i x ∈ U i} = (integralSubgroup K W : Set A) := by
    ext x
    change (∀ i, x i ∈ U i) ↔ (∀ i, x i ∈ K i) ∧ ∀ i ∈ W, x i = 1
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i hi => by simpa [U, hi] using h i⟩
      by_cases hi : i ∈ W
      · rw [show x i = 1 by simpa [U, hi] using h i]
        exact (K i).one_mem
      simpa [U, hi] using h i
    · rintro ⟨hx, hx'⟩ i
      by_cases hi : i ∈ W
      · simp [U, hi, hx' i hi]
      simpa [U, hi] using hx i
  have hv := Langlands.measure_cylinder_mul_prod f K
    (fun _ => ⟨(Set.toFinite _).isCompact, isOpen_discrete _⟩) hB ho W (lift_finite K W)
    μ ν U (fun _ => isOpen_discrete _) (fun i hi => by simp [U, hi])
  have hm : μ (integralSubgroup K W) = ∏ i ∈ W, (Nat.card (C i) : ℝ≥0∞)⁻¹ := by
    have hn := (ho.measure_pos μ ⟨1, fun i => (K i).one_mem⟩).ne'
    apply (ENNReal.mul_left_inj hn hB.measure_ne_top).mp
    rw [hU, Finset.prod_coe_sort W (fun i => ν i (K i)), ← hnorm,
      Finset.prod_coe_sort W (fun i => ν i (U i))] at hv
    rw [hv, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by simp [U, hi, hpt]
  refine ⟨hm, ?_⟩
  rw [Measure.real, hm, ENNReal.toReal_prod, Finset.prod_coe_sort W
    (fun i => (Nat.card (C i) : ℝ)), ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_cancel₀]
    exact_mod_cast Nat.card_pos (α := C i) |>.ne'

end Langlands.Stabilization.Descent
