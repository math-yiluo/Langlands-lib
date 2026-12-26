import Langlands.Endoscopy.EllipticSL2.TraceFibre

/-! # Compatibility of elliptic transfers on common regular traces -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact

section Scalar

variable {F : Type} [NontriviallyNormedField F] {d : F} [Fact (¬ IsSquare d)]
  [MeasurableSpace (Torus d)] (dt : Measure (Torus d)) (L : ℂ) (t : Fˣ)

/-- Remove the volume, pinning and lambda factors from a transfer value. -/
def traceScalar : ℂ := (dt.real Set.univ : ℂ) / (normWeight d (t : F) * L)

omit [MeasurableSpace (Torus d)] in
private theorem weight_ne_zero : normWeight d (t : F) ≠ 0 := by
  intro he
  have ht := normWeight_sq (d := d) t.ne_zero
  simp [he] at ht

variable [ProperSpace F] [dt.IsHaarMeasure]

theorem traceScalar_ne_zero (hL : L ≠ 0) : traceScalar dt L t ≠ 0 := by
  apply div_ne_zero _ (mul_ne_zero (weight_ne_zero t) hL)
  exact_mod_cast (measureReal_univ_pos (μ := dt)).ne'

theorem traceScalar_mul_regularTransfer [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
    (μ : Measure (SL(2, F))) (f : SL(2, F) → ℂ) (v : AbsoluteValue F ℝ)
    (hl : LocalClasses d) (hL : L ≠ 0) (u : Fˣ) {z : Torus d} (hz : z.val.val.im ≠ 0) :
    traceScalar dt L t * regularTransfer μ dt f v L t u z =
      ∑ i, factor v 1 z (orbitRep z u i) * groupOrbit μ f (orbitRep z u i) := by
  have hv : (dt.real Set.univ : ℂ) ≠ 0 := by
    exact_mod_cast (measureReal_univ_pos (μ := dt)).ne'
  have ht := weight_ne_zero (d := d) t
  rw [traceScalar, regularTransfer, ite_eq_left hz, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : Matches z (orbitRep z u i) := ⟨hz, orbitRep_trace _ _ _⟩
  rw [factor_eq_entry v L hl hm, factor_eq_entry v 1 hl hm]
  field_simp

end Scalar

variable {F : Type} [NontriviallyNormedField F] {ι : Type*} (d : ι → F)
  [∀ i, Fact (¬ IsSquare (d i))] [∀ i, MeasurableSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) (L : ι → ℂ) (t : ι → Fˣ)

/-- Transfers in different quadratic presentations give one normalized value per
regular trace. Comparing a presentation with itself includes the inversion condition. -/
def TraceCompatible (g : ∀ i, Torus (d i) → ℂ) : Prop :=
  ∀ i j (z : Torus (d i)) (w : Torus (d j)), z.val.val.im ≠ 0 → w.val.val.im ≠ 0 →
    torusTrace z = torusTrace w → traceScalar (dt i) (L i) (t i) * g i z =
      traceScalar (dt j) (L j) (t j) * g j w

variable [ProperSpace F] [CharZero F] [∀ i, (dt i).IsHaarMeasure]
  (hL : ∀ i, L i ≠ 0)

include hL in
theorem traceCompatible_of_regularTransfer [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
    (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] (f : SL(2, F) → ℂ) (v : AbsoluteValue F ℝ)
    (hl : ∀ i, LocalClasses (d i)) {g : ∀ i, Torus (d i) → ℂ}
    (hg : ∀ i, ∃ u : Fˣ, u ∉ normSubgroup (d i) ∧ ∀ z : Torus (d i), z.val.val.im ≠ 0 →
      g i z = regularTransfer μ (dt i) f v (L i) (t i) u z) : TraceCompatible d dt L t g := by
  intro i j z w hz hw ht
  obtain ⟨u,hu,hi⟩ := hg i
  obtain ⟨u',hu',hj⟩ := hg j
  rw [hi z hz, hj w hw, traceScalar_mul_regularTransfer _ _ _ _ _ _ (hl i) (hL i) _ hz,
    traceScalar_mul_regularTransfer _ _ _ _ _ _ (hl j) (hL j) _ hw]
  obtain ⟨p,hp⟩ := reindex_orbitRep_of_sameTrace (hl i) (hl j) hz hw hu hu' ht
  refine Fintype.sum_equiv p _ _ fun k => ?_
  have hm : Matches z (orbitRep z u k) := ⟨hz, orbitRep_trace _ _ _⟩
  have hm' : Matches z (orbitRep w u' (p k)) := ⟨hz, (orbitRep_trace _ _ _).trans ht.symm⟩
  rw [groupOrbit_isConj μ f (hp k), factor_isConj v 1 (hl i) hm hm' (hp k),
    factor_eq_of_regular_sameTrace v 1 (hl i) (hl j) hz hw ht]

variable {d dt L t} {g g' : ∀ i, Torus (d i) → ℂ}

include hL in
theorem TraceCompatible.inv (h : TraceCompatible d dt L t g) (hg : ∀ i, Continuous (g i))
    (i : ι) (z : Torus (d i)) : g i z⁻¹ = g i z := by
  suffices he : (fun w => g i w⁻¹) = g i from congrFun he z
  apply eq_of_eqOn_regular ((hg i).comp continuous_inv) (hg i)
  intro w hw
  exact mul_left_cancel₀ (traceScalar_ne_zero _ _ _ (hL i))
    (h i i w⁻¹ w (by rw [torus_inv_val]; simpa using hw) hw (torusTrace_inv w))

include hL in
theorem TraceCompatible.eq_of_representatives (h : TraceCompatible d dt L t g)
    (h' : TraceCompatible d dt L t g') (hg : ∀ i, Continuous (g i)) (hg' : ∀ i, Continuous (g' i))
    (he : ∀ i, ∃ j, IsSquare (d i * d j) ∧ g j = g' j) : g = g' := by
  funext i
  obtain ⟨j,hs,hj⟩ := he i
  apply eq_of_eqOn_regular (hg i) (hg' i)
  intro z hz
  obtain ⟨w,hw,ht⟩ := exists_regular_sameTrace hs hz
  apply mul_left_cancel₀ (traceScalar_ne_zero (dt i) (L i) (t i) (hL i))
  rw [h i j z w hz hw ht, h' i j z w hz hw ht, hj]

end Langlands.Endoscopy.EllipticSL2
