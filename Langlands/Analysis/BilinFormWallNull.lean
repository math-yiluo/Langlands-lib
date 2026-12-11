import Langlands.Analysis.Local.PolynomialZeroSet
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Null quadratic levels on nonisotropic walls -/

noncomputable section

open Filter Module MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

/-- In the given basis, the polynomial for the diagonal of a bilinear form. -/
def bilinFormDiagonalPolynomial (B : LinearMap.BilinForm ℝ E) (b : Basis ι ℝ E) :
    MvPolynomial ι ℝ :=
  ∑ i, ∑ j, MvPolynomial.C (B (b i) (b j)) * MvPolynomial.X i * MvPolynomial.X j

theorem eval_bilinFormDiagonalPolynomial (B : LinearMap.BilinForm ℝ E)
    (b : Basis ι ℝ E) (x : E) :
    MvPolynomial.eval (b.repr x) (bilinFormDiagonalPolynomial B b) = B x x := by
  conv_rhs => rw [← b.sum_repr x]
  simp only [bilinFormDiagonalPolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit [Fintype ι] in
/-- On the orthogonal wall to a nonisotropic vector, a symmetric bilinear
form of rank at least two has a nonzero diagonal value. -/
theorem exists_bilinForm_self_ne_zero_on_wall (B : LinearMap.BilinForm ℝ E)
    (hB : B.IsSymm) (u : E) (hu : B u u ≠ 0)
    (hr : 1 < finrank ℝ (LinearMap.range B)) :
    ∃ x : LinearMap.ker (B u), B (x : E) x ≠ 0 := by
  by_contra! h
  have hWall {x y : E} (hx : B u x = 0) (hy : B u y = 0) : B x y = 0 := by
    have hx' := h ⟨x, hx⟩
    have hy' := h ⟨y, hy⟩
    have hxy := h ⟨x + y, by simp only [LinearMap.mem_ker, map_add, hx, hy, add_zero]⟩
    change B x x = 0 at hx'
    change B y y = 0 at hy'
    change B (x + y) (x + y) = 0 at hxy
    simp only [map_add, LinearMap.add_apply, hx', hy'] at hxy
    rw [show B y x = B x y from hB.eq y x] at hxy
    linarith
  have hle : LinearMap.range B ≤ ℝ ∙ B u := by
    rintro a ⟨x, rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨B u x / B u u, ?_⟩
    let c (v : E) := B u v / B u u
    let v₀ (v : E) := v - c v • u
    have hmem (v : E) : B u (v₀ v) = 0 := by
      simp only [v₀, c, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu, sub_self]
    ext y
    change c x * B u y = B x y
    have hxy := hWall (hmem x) (hmem y)
    have hx := hB.eq x u
    change B x u = B u x at hx
    simp only [v₀, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hx] at hxy
    dsimp [c] at hxy ⊢
    field_simp [hu] at hxy ⊢
    nlinarith
  have hBu : B u ≠ 0 := fun hzero ↦ hu (DFunLike.congr_fun hzero u)
  have hle' := Submodule.finrank_mono hle
  rw [finrank_span_singleton hBu] at hle'
  exact (not_lt_of_ge hle') hr

end Langlands.Analysis

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The diagonal of a bilinear form with a nonzero diagonal value is
nonzero almost everywhere for Lebesgue measure at any Haar normalization. -/
theorem ae_bilinForm_self_ne_zero (B : LinearMap.BilinForm ℝ E)
    (hB : ∃ x, B x x ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, B x x ≠ 0 := by
  let d := finrank ℝ E
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv
  let p := bilinFormDiagonalPolynomial B b
  have he (x : E) : MvPolynomial.eval (e x) p = B x x := by
    exact eval_bilinFormDiagonalPolynomial B b x
  have hp : p ≠ 0 := by
    obtain ⟨x, hx⟩ := hB
    intro hp
    apply hx
    rw [← he, hp, map_zero]
  have hv : ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)), MvPolynomial.eval y p ≠ 0 :=
    ae_eval_ne_zero (volume : Measure ℝ) d p hp
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hm : μ.map e = Measure.addHaarScalarFactor (μ.map e) volume • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hne : MeasurableSet {y : Fin d → ℝ | MvPolynomial.eval y p ≠ 0} :=
    (isOpen_compl_singleton.preimage (MvPolynomial.continuous_eval p)).measurableSet
  have hv' : ∀ᵐ y ∂μ.map e, MvPolynomial.eval y p ≠ 0 := by
    rw [hm]
    exact Measure.ae_smul_measure hv _
  have h := (ae_map_iff e.continuous.measurable.aemeasurable hne).mp hv'
  simpa only [he] using h

/-- The intersection of the quadratic zero level and a nonisotropic
orthogonal wall has measure zero in the wall when the form has rank at
least two. -/
theorem ae_bilinForm_self_ne_zero_on_wall (B : LinearMap.BilinForm ℝ E)
    (hB : B.IsSymm) (u : E) (hu : B u u ≠ 0)
    (hr : 1 < finrank ℝ (LinearMap.range B))
    (μ : Measure (LinearMap.ker (B u))) [μ.IsAddHaarMeasure] :
    ∀ᵐ x : LinearMap.ker (B u) ∂μ, B (x : E) x ≠ 0 :=
  ae_bilinForm_self_ne_zero (B.restrict (LinearMap.ker (B u)))
    (exists_bilinForm_self_ne_zero_on_wall B hB u hu hr) μ

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the quadratic level function in the normal
direction vanishes along its orthogonal wall. -/
theorem fderiv_bilinForm_self_wall_normal (B : LinearMap.BilinForm ℝ E)
    (hB : B.IsSymm) {u x : E} (hx : B u x = 0) :
    fderiv ℝ (fun y ↦ B y y) x u = 0 := by
  have h := B.toContinuousBilinearMap.hasFDerivAt.clm_apply
    (hasFDerivAt_id (𝕜 := ℝ) x)
  have hu := DFunLike.congr_fun h.fderiv u
  change fderiv ℝ (fun y ↦ B y y) x u = B x u + B u x at hu
  rw [hu, show B x u = B u x from hB.eq x u, hx, add_zero]

end Langlands.Analysis
