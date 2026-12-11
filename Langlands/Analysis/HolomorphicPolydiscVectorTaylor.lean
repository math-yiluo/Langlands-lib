import Langlands.Analysis.HolomorphicPolydiscTaylor
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Finite-dimensional vector-valued Taylor series on a polydisc -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A Taylor series at the origin that sums absolutely at every point of the polydisc. -/
def HasAbsolutePolydiscTaylorSeries (R : ι → ℝ) (f : (ι → ℂ) → E) : Prop :=
  ∃ c : (ι → ℕ) → E, ∀ z, (∀ i, ‖z i‖ < R i) →
    HasSum (fun k : ι → ℕ => (∏ i, z i ^ k i) • c k) (f z) ∧
      Summable (fun k : ι → ℕ => ‖(∏ i, z i ^ k i) • c k‖)

private theorem hasAbsolutePolydiscTaylorSeries_scalar {R : ι → ℝ} (hR : ∀ i, 0 < R i)
    {f : (ι → ℂ) → ℂ} (hf : DifferentiableOn ℂ f {z | ∀ i, ‖z i‖ < R i}) :
    HasAbsolutePolydiscTaylorSeries R f := by
  let e := Fintype.equivFin ι
  let L : (Fin (Fintype.card ι) → ℂ) →L[ℂ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  let r := R ∘ e.symm
  let ρ (i : Fin (Fintype.card ι)) := r i / 2
  let ek := e.arrowCongr (Equiv.refl ℕ)
  have hρ (i : Fin (Fintype.card ι)) : 0 < ρ i := half_pos (hR (e.symm i))
  have hρr (i : Fin (Fintype.card ι)) : ρ i < r i := half_lt_self (hR (e.symm i))
  have hmaps : MapsTo L (polydisc r) {z | ∀ i, ‖z i‖ < R i} := by
    intro u hu i
    have hi : ‖u (e i)‖ < r (e i) := hu (e i)
    simpa only [L, r, Function.comp_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, Equiv.symm_apply_apply] using hi
  have hdiff : DifferentiableOn ℂ (f ∘ L) (polydisc r) :=
    hf.comp L.differentiable.differentiableOn hmaps
  let c (k : ι → ℕ) := polydiscTaylorCoeff ρ (f ∘ L) (ek k)
  refine ⟨c, fun z hz => ?_⟩
  let y := z ∘ e.symm
  have hy : y ∈ polydisc r := fun j => hz (e.symm j)
  have hLy : L y = z := by
    funext i
    simp only [L, y, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      Function.comp_apply, Equiv.symm_apply_apply]
  have hterm (k : ι → ℕ) :
      ((fun l => polydiscTaylorCoeff ρ (f ∘ L) l * ∏ j, y j ^ l j) ∘ ek) k =
        (∏ i, z i ^ k i) • c k := by
    have hp : (∏ j, y j ^ (ek k) j) = ∏ i, z i ^ k i :=
      e.symm.prod_comp (fun i => z i ^ k i)
    simp only [Function.comp_apply, hp, c, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_⟩
  · have hs := ek.hasSum_iff.mpr (hasSum_polydiscTaylorCoeff hρ hρr hdiff hy)
    rw [funext hterm] at hs
    simpa only [Function.comp_apply, hLy] using hs
  · have hs := ek.summable_iff.mpr (summable_norm_polydiscTaylorCoeff hρ hρr hdiff hy)
    change Summable (fun k => ‖((fun l =>
      polydiscTaylorCoeff ρ (f ∘ L) l * ∏ j, y j ^ l j) ∘ ek) k‖) at hs
    simpa only [hterm] using hs

/-- Holomorphic functions with finite-dimensional values have absolutely summable Taylor
series on the full polydisc. -/
theorem hasAbsolutePolydiscTaylorSeries [FiniteDimensional ℂ E] {R : ι → ℝ} (hR : ∀ i, 0 < R i)
    {f : (ι → ℂ) → E} (hf : DifferentiableOn ℂ f {z | ∀ i, ‖z i‖ < R i}) :
    HasAbsolutePolydiscTaylorSeries R f := by
  let b := Module.finBasis ℂ E
  let L (j : Fin (Module.finrank ℂ E)) : E →L[ℂ] ℂ := (b.coord j).toContinuousLinearMap
  have hscalar (j : Fin (Module.finrank ℂ E)) :
      HasAbsolutePolydiscTaylorSeries R (L j ∘ f) :=
    hasAbsolutePolydiscTaylorSeries_scalar hR ((L j).differentiable.comp_differentiableOn hf)
  choose c hc using hscalar
  let v (k : ι → ℕ) := ∑ j, c j k • b j
  refine ⟨v, fun z hz => ?_⟩
  let t (j : Fin (Module.finrank ℂ E)) (k : ι → ℕ) := (∏ i, z i ^ k i) • c j k
  have hterm (k : ι → ℕ) : (∏ i, z i ^ k i) • v k = ∑ j, t j k • b j := by
    simp only [v, t, Finset.smul_sum, smul_smul, smul_eq_mul]
  have hsum (j : Fin (Module.finrank ℂ E)) :
      HasSum (fun k => t j k • b j) (L j (f z) • b j) :=
    (hc j z hz).1.smul_const (b j)
  have habs (j : Fin (Module.finrank ℂ E)) : Summable fun k => ‖t j k • b j‖ := by
    simpa only [t, norm_smul] using (hc j z hz).2.mul_right ‖b j‖
  refine ⟨?_, ?_⟩
  · have hs := hasSum_sum (s := Finset.univ) (fun j _ => hsum j)
    simpa only [hterm, L, LinearMap.coe_toContinuousLinearMap', b.coord_apply, b.sum_repr]
      using hs
  · simp only [hterm]
    exact (summable_sum (s := Finset.univ) fun j _ => habs j).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)

end Langlands.Analysis
