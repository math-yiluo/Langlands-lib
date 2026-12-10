import Langlands.Analysis.SmoothLinearDeterminant
import Langlands.Representation.Archimedean.RealAdjointCentralizerQuadraticRadial
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The transverse square-root weight for the quadratic radial operator -/

noncomputable section

open Filter Module TopologicalSpace
open scoped ContDiff
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

section ProductRule

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem iteratedFDeriv_two_snoc_eq_fderiv
    {F : V → E} {x : V} (hF : ContDiffAt ℝ 2 F x) (u w : V) :
    iteratedFDeriv ℝ 2 F x (Fin.snoc (fun _ : Fin 1 ↦ u) w) =
      fderiv ℝ (fun y ↦ fderiv ℝ F y w) x u := by
  have h := (hF.differentiableAt_iteratedFDeriv (by norm_num : (1 : ℕ∞ω) < 2)
    ).iteratedFDeriv_succ_apply_left' (m := Fin.snoc (fun _ : Fin 1 ↦ u) w)
  have ht : Fin.tail (α := fun _ ↦ V) (Fin.snoc (fun _ : Fin 1 ↦ u) w) =
      fun _ : Fin 1 ↦ w := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact Fin.snoc_last _ _
  simpa only [Fin.snoc_apply_zero, ht, iteratedFDeriv_one_apply] using h

private theorem iteratedFDeriv_two_snoc_smul
    {δ : V → ℝ} {F : V → E} {x : V} (hδ : ContDiffAt ℝ 2 δ x)
    (hF : ContDiffAt ℝ 2 F x) (u w : V) :
    let m : Fin 2 → V := Fin.snoc (fun _ : Fin 1 ↦ u) w
    iteratedFDeriv ℝ 2 (fun y ↦ δ y • F y) x m =
      δ x • iteratedFDeriv ℝ 2 F x m + iteratedFDeriv ℝ 2 δ x m • F x +
        fderiv ℝ δ x u • fderiv ℝ F x w + fderiv ℝ δ x w • fderiv ℝ F x u := by
  dsimp only
  let dδ (y : V) := fderiv ℝ δ y w
  let dF (y : V) := fderiv ℝ F y w
  have hdδ : DifferentiableAt ℝ dδ x :=
    ((hδ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one).clm_apply
      (differentiableAt_const w)
  have hdF : DifferentiableAt ℝ dF x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one).clm_apply
      (differentiableAt_const w)
  have hδ₁ := hδ.differentiableAt (by simp)
  have hF₁ := hF.differentiableAt (by simp)
  have hEq : (fun y ↦ fderiv ℝ (fun z ↦ δ z • F z) y w) =ᶠ[nhds x]
      fun y ↦ δ y • dF y + dδ y • F y := by
    filter_upwards [hδ.eventually (by simp), hF.eventually (by simp)] with y hδy hFy
    rw [fderiv_fun_smul (hδy.differentiableAt (by simp)) (hFy.differentiableAt (by simp))]
    rfl
  have hδF : ContDiffAt ℝ 2 (fun y ↦ δ y • F y) x := hδ.smul hF
  have hProduct : HasFDerivAt (fun y ↦ δ y • dF y + dδ y • F y) _ x :=
    (hδ₁.hasFDerivAt.smul hdF.hasFDerivAt).add (hdδ.hasFDerivAt.smul hF₁.hasFDerivAt)
  rw [iteratedFDeriv_two_snoc_eq_fderiv hδF, hEq.fderiv_eq,
    iteratedFDeriv_two_snoc_eq_fderiv hδ, iteratedFDeriv_two_snoc_eq_fderiv hF,
    hProduct.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, dδ, dF]
  abel

private theorem bilinFormLaplacian_smul_of_derivative_eq_pairing
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (hSymm : B.IsSymm) (b : Basis ι ℝ V)
    {δ : V → ℝ} {F : V → E} {x v : V} (hδ : ContDiffAt ℝ 2 δ x) (hF : ContDiffAt ℝ 2 F x)
    (hv : ∀ w, fderiv ℝ δ x w = (δ x / 2) * B v w) :
    bilinFormLaplacian B hB b (fun y ↦ δ y • F y) x =
      δ x • (bilinFormLaplacian B hB b F x + fderiv ℝ F x v) +
        bilinFormLaplacian B hB b δ x • F x := by
  let d := B.dualBasis hB b
  have hbd (i : ι) : fderiv ℝ δ x (d i) = (δ x / 2) * b.repr v i := by
    rw [hv, hSymm.eq]
    congr 1
    exact bilinForm_dualBasis_apply_eq_repr B hB b i v
  have hdb (i : ι) : fderiv ℝ δ x (b i) = (δ x / 2) * d.repr v i := by
    rw [hv, LinearMap.BilinForm.dualBasis_repr_apply]
  have hsum₁ : (∑ i, fderiv ℝ δ x (d i) • fderiv ℝ F x (b i)) =
      (δ x / 2) • fderiv ℝ F x v := by
    simp_rw [hbd, mul_smul]
    rw [← Finset.smul_sum]
    simp_rw [← map_smul]
    rw [← map_sum, b.sum_repr, map_smul]
  have hsum₂ : (∑ i, fderiv ℝ δ x (b i) • fderiv ℝ F x (d i)) =
      (δ x / 2) • fderiv ℝ F x v := by
    simp_rw [hdb, mul_smul]
    rw [← Finset.smul_sum]
    simp_rw [← map_smul]
    rw [← map_sum, d.sum_repr, map_smul]
  dsimp only [d] at hsum₁ hsum₂
  unfold bilinFormLaplacian
  simp_rw [iteratedFDeriv_two_snoc_smul hδ hF, Finset.sum_add_distrib]
  rw [← Finset.smul_sum, ← Finset.sum_smul, hsum₁, hsum₂, smul_add,
    add_assoc, add_assoc, ← add_smul, add_halves]
  abel

end ProductRule

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {s : L}

local notation "P" => LinearMap.range (LieAlgebra.ad ℝ L s)
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z

private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z

private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace

private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace

private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

variable (s) in
theorem contDiff_adjointTransverseDeterminant :
    ContDiff ℝ ∞ (adjointTransverseDeterminant s) := by
  let A : Z →L[ℝ] (P →L[ℝ] P) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (adjointCentralizerTransverseAction s)).toContinuousLinearMap
  have hA : ContDiff ℝ ∞ (fun x : Z ↦ A x) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Z) (F := P →L[ℝ] P) A
  change ContDiff ℝ ∞ (fun x : Z ↦ (A x).det)
  exact (contDiff_continuousLinearMap_det (E := P)).comp hA

variable (s) in
/-- The square-root transverse weight, positive on the invertible locus. -/
def adjointTransverseWeight (x : Z) : ℝ :=
  Real.sqrt |adjointTransverseDeterminant s x|

theorem contDiffAt_adjointTransverseWeight {x : Z} (hx : adjointTransverseDeterminant s x ≠ 0) :
    ContDiffAt ℝ ∞ (adjointTransverseWeight s) x :=
  ((contDiff_adjointTransverseDeterminant s).contDiffAt.abs hx).sqrt (abs_ne_zero.mpr hx)

theorem fderiv_adjointTransverseWeight_apply {x : Z} (hx : adjointTransverseDeterminant s x ≠ 0)
    (y : Z) :
    fderiv ℝ (adjointTransverseWeight s) x y =
      (adjointTransverseWeight s x / 2) *
        deriv (fun t : ℝ ↦ Real.log |adjointTransverseDeterminant s (x + t • y)|) 0 := by
  let δ := adjointTransverseWeight s
  have hn : δ x ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hx)).ne'
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have hd := (contDiffAt_adjointTransverseWeight hx).differentiableAt (by simp)
  have hdline : HasDerivAt (fun t : ℝ ↦ δ (x + t • y)) (fderiv ℝ δ x y) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hd.hasFDerivAt hline (by simp)
  have hlog := (hdline.log (by simpa using hn)).deriv
  simp only [adjointTransverseWeight, δ, Real.log_sqrt (abs_nonneg _), deriv_div_const,
    zero_smul, add_zero] at hlog
  calc
    _ = (deriv (fun t : ℝ ↦ Real.log |adjointTransverseDeterminant s (x + t • y)|) 0 / 2) *
        δ x := (div_eq_iff hn).mp hlog.symm
    _ = _ := by change _ = (δ x / 2) * _; ring

/-- Multiplication by the transverse square-root weight removes the first-order term in the
quadratic radial operator. The remaining zeroth-order term is the centralizer Laplacian of
the weight. -/
theorem bilinFormLaplacian_adjointCentralizer_weighted
    {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (b : Basis ι ℝ L) (bZ : Basis κ ℝ Z) {x : Z} (a : P ≃ₗ[ℝ] P)
    (ha : (a : P →ₗ[ℝ] P) = adjointCentralizerTransverseAction s x)
    {F : L → E} (hF : ContDiffAt ℝ 2 F (x : L))
    (hinv : ∀ u : L, ∀ᶠ z in nhds (x : L), fderiv ℝ F z ⁅u, z⁆ = 0) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs
    let δ := adjointTransverseWeight s
    bilinFormLaplacian (V := Z) BZ hZ bZ (fun z : Z ↦ δ z • F (z : L)) x =
      δ x • bilinFormLaplacian B hnd b F (x : L) +
        bilinFormLaplacian (V := Z) BZ hZ bZ δ x • F (x : L) := by
  intro BZ hZ δ
  obtain ⟨v, hv, hrad⟩ := exists_bilinFormLaplacian_adjointCentralizer B hB hnd hSymm hs b bZ a ha
  have hx : adjointTransverseDeterminant s x ≠ 0 := by
    rw [adjointTransverseDeterminant, ← ha]
    exact a.isUnit_det'.ne_zero
  let j := realAdjointCentralizerInclusion s
  have hFZ : ContDiffAt ℝ 2 (fun z : Z ↦ F (z : L)) x :=
    hF.comp x j.contDiff.contDiffAt
  have hδ : ContDiffAt ℝ 2 δ x := (contDiffAt_adjointTransverseWeight hx).of_le (by simp)
  have hδ' (w : Z) : fderiv ℝ δ x w = (δ x / 2) * BZ v w := by
    change fderiv ℝ (adjointTransverseWeight s) x w = _ * B (v : L) (w : L)
    rw [fderiv_adjointTransverseWeight_apply hx, hv]
  have hSymmZ : BZ.IsSymm := ⟨fun v w ↦ hSymm.eq (v : L) (w : L)⟩
  rw [bilinFormLaplacian_smul_of_derivative_eq_pairing (V := Z) BZ hZ
    hSymmZ bZ hδ hFZ hδ', hrad hF hinv]

end Langlands.Archimedean
