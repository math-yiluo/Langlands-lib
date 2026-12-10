import Langlands.HarmonicAnalysis.Distribution.BilinFormLaplacianTest

/-! # Multiplication by a weight in the quadratic test operator -/

noncomputable section

open Filter Module Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Opens E}

section Hessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] in
/-- The quadratic contraction of a smooth real function is smooth on its open domain. -/
theorem contDiffOn_bilinFormLaplacian
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (b : Basis ι ℝ E)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ ∞ (bilinFormLaplacian B hB b g) Ω := by
  have hg₂ := (hg.fderiv_of_isOpen Ω.isOpen (m := ∞) (by simp)).fderiv_of_isOpen
    Ω.isOpen (m := ∞) (by simp)
  change ContDiffOn ℝ ∞ (fun x ↦ bilinFormLaplacian B hB b g x) Ω
  simp only [bilinFormLaplacian, iteratedFDeriv_two_apply, Fin.snoc_apply_zero,
    show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  exact ContDiffOn.sum fun i _ ↦
    (hg₂.clm_apply (contDiffOn_const (c := B.dualBasis hB b i))).clm_apply
      (contDiffOn_const (c := b i))

omit [FiniteDimensional ℝ E] in
private theorem bilinFormLaplacian_eq_sum_fderiv
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (b : Basis ι ℝ E)
    {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ ∞ g x) :
    bilinFormLaplacian B hB b g x =
      ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (B.dualBasis hB b i)) x (b i) := by
  simp only [bilinFormLaplacian, iteratedFDeriv_two_apply, Fin.snoc_apply_zero,
    show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let eval := ContinuousLinearMap.apply ℝ ℝ (B.dualBasis hB b i)
  have h := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  change _ = fderiv ℝ (eval ∘ fderiv ℝ g) x (b i)
  rw [(eval.hasFDerivAt.comp x h).fderiv, ContinuousLinearMap.comp_apply]
  exact (hg.isSymmSndFDerivAt (by simp)) (B.dualBasis hB b i) (b i)

end Hessian

set_option maxHeartbeats 1500000 in
/-- The transposed quadratic radial operator conjugated by a smooth weight,
with the zeroth-order term kept as the quadratic contraction of the weight. -/
theorem bilinFormLaplacianTestCLM_weighted
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    {δ : E → ℝ} (hδ : ContDiffOn ℝ ∞ δ Ω)
    {W : E → E} (hW : ContDiffOn ℝ ∞ W Ω)
    (hpair : ∀ x ∈ Ω, ∀ u, fderiv ℝ δ x u = (δ x / 2) * B (W x) u)
    (f : 𝓓(Ω, ℝ)) :
    let b := Module.finBasis ℝ E
    let L := bilinFormLaplacianTestCLM (Ω := Ω) B hB b
    localScalarMultiplierCLM hδ (L f) =
      L (localScalarMultiplierCLM hδ f) +
        vectorFieldDivergenceTest hW (localScalarMultiplierCLM hδ f) +
        localScalarMultiplierCLM (contDiffOn_bilinFormLaplacian B hB b hδ) f := by
  intro b L
  let d := B.dualBasis hB b
  let g := localScalarMultiplierCLM hδ f
  ext x
  by_cases hx : x ∈ Ω
  · have hδx := hδ.contDiffAt (Ω.isOpen.mem_nhds hx)
    have hfx : ContDiffAt ℝ ∞ (f : E → ℝ) x := f.contDiff.contDiffAt
    have hδ₁ := (hδx.differentiableAt (by simp)).hasFDerivAt
    have hf₁ := (hfx.differentiableAt (by simp)).hasFDerivAt
    have hδ₂ (i : Fin (finrank ℝ E)) :=
      (ContinuousLinearMap.apply ℝ ℝ (d i)).hasFDerivAt.comp x
        (((hδx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt)
    have hf₂ (i : Fin (finrank ℝ E)) :=
      (ContinuousLinearMap.apply ℝ ℝ (d i)).hasFDerivAt.comp x
        (((hfx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt)
    let H (u : E → ℝ) (i : Fin (finrank ℝ E)) := fderiv ℝ (fun y ↦ fderiv ℝ u y (d i)) x (b i)
    have hHδ (i : Fin (finrank ℝ E)) : fderiv ℝ (fderiv ℝ δ) x (b i) (d i) = H δ i :=
      (DFunLike.congr_fun (hδ₂ i).fderiv (b i)).symm
    have hHf (i : Fin (finrank ℝ E)) : fderiv ℝ (fderiv ℝ f) x (b i) (d i) = H f i :=
      (DFunLike.congr_fun (hf₂ i).fderiv (b i)).symm
    have hL (u : 𝓓(Ω, ℝ)) : L u x = ∑ i, H u i :=
      (bilinFormLaplacianTestCLM_apply B hB b u x).trans
        (bilinFormLaplacian_eq_sum_fderiv B hB b u.contDiff.contDiffAt)
    have hP (i : Fin (finrank ℝ E)) :
        H g i = f x * H δ i + δ x * H f i +
          fderiv ℝ f x (b i) * fderiv ℝ δ x (d i) +
          fderiv ℝ δ x (b i) * fderiv ℝ f x (d i) := by
      have hG : (fun y ↦ fderiv ℝ g y (d i)) =ᶠ[𝓝 x]
          fun y ↦ f y * fderiv ℝ δ y (d i) + δ y * fderiv ℝ f y (d i) := by
        filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
        have hδy := (hδ.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt (by simp)
        have hfy := f.contDiff.differentiable (by simp) y
        have hg : (g : E → ℝ) = (f : E → ℝ) * δ := funext (localScalarMultiplierCLM_apply hδ f)
        rw [hg, (hfy.hasFDerivAt.mul hδy.hasFDerivAt).fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
      have hp := ((hf₁.mul (hδ₂ i)).add (hδ₁.mul (hf₂ i))).fderiv
      change fderiv ℝ (fun y ↦ f y * fderiv ℝ δ y (d i) + δ y * fderiv ℝ f y (d i)) x = _ at hp
      change fderiv ℝ (fun y ↦ fderiv ℝ g y (d i)) x (b i) = _
      rw [hG.fderiv_eq, hp]
      simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hHδ, hHf]
      ring
    let c (i : Fin (finrank ℝ E)) := (b.coord i).toContinuousLinearMap
    let hc (i : Fin (finrank ℝ E)) := (c i).contDiff.comp_contDiffOn hW
    have hgrad (i : Fin (finrank ℝ E)) (y : E) (hy : y ∈ Ω) :
        δ y * c i (W y) = 2 * fderiv ℝ δ y (d i) := by
      rw [hpair y hy, hSymm.eq, bilinForm_dualBasis_apply_eq_repr B hB b]
      change δ y * b.repr (W y) i = _
      ring
    have hterm (i : Fin (finrank ℝ E)) :
        TestFunction.lineDerivCLM ℝ (k := ⊤) (b i) (localScalarMultiplierCLM (hc i) g) x =
          2 * (f x * H δ i + fderiv ℝ f x (b i) * fderiv ℝ δ x (d i)) := by
      rw [lineDerivCLM_smoothTest_apply]
      have heq : (localScalarMultiplierCLM (hc i) g : E → ℝ) =ᶠ[𝓝 x]
          fun y ↦ 2 * (f y * fderiv ℝ δ y (d i)) := by
        filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
        change (f y * δ y) * c i (W y) = _
        rw [mul_assoc, hgrad i y hy]
        ring
      have h := ((hf₁.mul (hδ₂ i)).const_mul 2).fderiv
      change fderiv ℝ (fun y ↦ 2 * (f y * fderiv ℝ δ y (d i))) x = _ at h
      rw [heq.fderiv_eq, h]
      simp only [smul_apply, smul_eq_mul, add_apply, Function.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hHδ]
      ring
    have hdiv :
        vectorFieldDivergenceTest hW g x =
          -∑ i, 2 * (f x * H δ i + fderiv ℝ f x (b i) * fderiv ℝ δ x (d i)) := by
      rw [vectorFieldDivergenceTest_eq_neg_sum_lineDeriv, neg_apply]
      apply congrArg Neg.neg
      change (FunLike.coeAddMonoidHom 𝓓(Ω, ℝ) E ℝ
        (∑ i, TestFunction.lineDerivCLM ℝ (b i) (localScalarMultiplierCLM (hc i) g))) x = _
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ hterm i
    have hd (i : Fin (finrank ℝ E)) : fderiv ℝ δ x (d i) = (δ x / 2) * b.repr (W x) i := by
      rw [hpair x hx, hSymm.eq, bilinForm_dualBasis_apply_eq_repr B hB b]
    have hb (i : Fin (finrank ℝ E)) : fderiv ℝ δ x (b i) = (δ x / 2) * d.repr (W x) i := by
      rw [hpair x hx, LinearMap.BilinForm.dualBasis_repr_apply]
    have hcross₁ : ∑ i, fderiv ℝ f x (b i) * fderiv ℝ δ x (d i) =
        (δ x / 2) * fderiv ℝ f x (W x) := by
      simp_rw [hd, mul_left_comm (fderiv ℝ f x _), ← Finset.mul_sum, mul_comm (fderiv ℝ f x _),
        ← smul_eq_mul, ← map_smul]
      rw [← map_sum, b.sum_repr, map_smul]
    have hcross₂ : ∑ i, fderiv ℝ δ x (b i) * fderiv ℝ f x (d i) =
        (δ x / 2) * fderiv ℝ f x (W x) := by
      simp_rw [hb, mul_assoc, ← Finset.mul_sum, ← smul_eq_mul, ← map_smul]
      rw [← map_sum, d.sum_repr, map_smul]
    change localScalarMultiplierCLM hδ (L f) x =
      (L g + vectorFieldDivergenceTest hW g +
        localScalarMultiplierCLM (contDiffOn_bilinFormLaplacian B hB b hδ) f) x
    rw [add_apply, add_apply, localScalarMultiplierCLM_apply, localScalarMultiplierCLM_apply,
      hL f, hL g, hdiv, bilinFormLaplacian_eq_sum_fderiv B hB b hδx]
    simp only [hP, Finset.sum_add_distrib, ← Finset.mul_sum, hcross₁, hcross₂]
    ring
  · rw [TestFunction.zero_on_compl _ hx, TestFunction.zero_on_compl _ hx]

/-- The zeroth-order coefficient after conjugating the radial quadratic operator by a weight. -/
def bilinFormLaplacianWeightPotential (B : LinearMap.BilinForm ℝ E)
    (hB : B.Nondegenerate) (δ : E → ℝ) (x : E) : ℝ :=
  bilinFormLaplacian B hB (Module.finBasis ℝ E) δ x / δ x

theorem contDiffOn_bilinFormLaplacianWeightPotential
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) {δ : E → ℝ}
    (hδ : ContDiffOn ℝ ∞ δ Ω) (hne : ∀ x ∈ Ω, δ x ≠ 0) :
    ContDiffOn ℝ ∞ (bilinFormLaplacianWeightPotential B hB δ) Ω :=
  (contDiffOn_bilinFormLaplacian B hB (Module.finBasis ℝ E) hδ).div hδ hne

/-- In the transposed identity, multiplication by the weight intertwines the
quadratic operator minus the potential with the quadratic operator plus the drift. -/
theorem bilinFormLaplacianTestCLM_comp_weightPotential
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    {δ : E → ℝ} (hδ : ContDiffOn ℝ ∞ δ Ω) (hne : ∀ x ∈ Ω, δ x ≠ 0)
    {W : E → E} (hW : ContDiffOn ℝ ∞ W Ω)
    (hpair : ∀ x ∈ Ω, ∀ u, fderiv ℝ δ x u = (δ x / 2) * B (W x) u) :
    let b := Module.finBasis ℝ E
    let L := bilinFormLaplacianTestCLM (Ω := Ω) B hB b
    let hQ := contDiffOn_bilinFormLaplacianWeightPotential B hB hδ hne
    (localScalarMultiplierCLM hδ).comp (L - localScalarMultiplierCLM hQ) =
      (L + vectorFieldDivergenceTest hW).comp (localScalarMultiplierCLM hδ) := by
  intro b L hQ
  apply ContinuousLinearMap.ext
  intro f
  have hmul :
      localScalarMultiplierCLM hδ (localScalarMultiplierCLM hQ f) =
        localScalarMultiplierCLM (contDiffOn_bilinFormLaplacian B hB b hδ) f := by
    ext x
    simp only [localScalarMultiplierCLM_apply, bilinFormLaplacianWeightPotential]
    by_cases hx : x ∈ Ω
    · rw [mul_assoc, div_mul_cancel₀ _ (hne x hx)]
    · have hfx : f x = 0 := f.zero_on_compl hx
      rw [hfx, zero_mul, zero_mul, zero_mul]
  have h := bilinFormLaplacianTestCLM_weighted B hB hSymm hδ hW hpair f
  change localScalarMultiplierCLM hδ (L f) =
    L (localScalarMultiplierCLM hδ f) + vectorFieldDivergenceTest hW (localScalarMultiplierCLM hδ f) +
      localScalarMultiplierCLM (contDiffOn_bilinFormLaplacian B hB b hδ) f at h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sub_apply, add_apply,
    map_sub, hmul, h, add_sub_cancel_right]

end Langlands.HarmonicAnalysis
