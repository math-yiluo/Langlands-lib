import Langlands.AbelianScheme.ComplexTorusVarietyStatement
import Langlands.AbelianScheme.ComplexTorusThetaEmbeddingStatement
import Langlands.AbelianScheme.ComplexTorusQuotientManifold
import Langlands.AlgebraicGeometry.PointManifold.ProjectiveSubmanifoldStatement
import Langlands.AlgebraicGeometry.PointManifold.ProjectiveChartPoints
import Langlands.Analysis.SeveralComplex.HolomorphicAnalyticStatement

/-! # Riemann's theorem for complex tori from the theta embedding and Chow's theorem -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
  Langlands.AlgebraicGeometry.PointManifold.ProjectiveChartPoints ComplexTorusQuotient
  Langlands.AlgebraicGeometry.ProjectiveSpace

attribute [local instance] rationalSchemeTopology

/-- If holomorphic functions of several complex variables are analytic, then so is every
complex differentiable map `ℂ^d → ℂ^{N+1}`. -/
theorem contDiffAt_of_differentiable
    (hC : Langlands.Analysis.SeveralComplex.HolomorphicAnalyticStatement)
    {d N : ℕ} {θ : (Fin d → ℂ) → Fin (N + 1) → ℂ} (hθ : Differentiable ℂ θ)
    (z : Fin d → ℂ) : ContDiffAt ℂ ω θ z :=
  contDiffAt_pi.mpr fun k =>
    (hC d Set.univ (fun w => θ w k) isOpen_univ
      (differentiable_pi.mp hθ k).differentiableOn z (Set.mem_univ z)).contDiffAt

section ThetaMap

variable {d : ℕ} (Λ : Submodule ℤ (Fin d → ℂ)) [DiscreteTopology Λ] {N : ℕ}
  (θ : (Fin d → ℂ) → Fin (N + 1) → ℂ)

/-- The map `[θ]` descended to the torus is analytic. -/
theorem contMDiff_lift_projPoint (hθ : ∀ z, ContDiffAt ℂ ω θ z) (hθ0 : ∀ z, θ z ≠ 0)
    (hwd : ∀ z w, z - w ∈ Λ → projPoint N (θ z) = projPoint N (θ w)) :
    letI := smoothSchemePointCharts (X := projectiveOver N)
      (smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N)
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω (lift Λ (fun z => projPoint N (θ z)) hwd) := by
  let := smoothSchemePointCharts (X := projectiveOver N)
    (smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N)
  intro q
  set C := chartAt (Fin d → ℂ) q
  have hsrc : C.source ∈ 𝓝 q := C.open_source.mem_nhds (mem_chart_source _ q)
  have hCq : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω C q :=
    contMDiffOn_chart.contMDiffAt hsrc
  refine ((contMDiffAt_projPoint_comp (hθ (C q)) (hθ0 (C q))).comp q hCq).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with q' hq'
  change lift Λ _ hwd q' = lift Λ _ hwd (proj Λ (C q'))
  rw [proj_chartAt Λ q q' hq']

/-- The map `[θ]` descended to the torus is an immersion. -/
theorem injective_mfderiv_lift_projPoint (hθ : ∀ z, ContDiffAt ℂ ω θ z) (hθ0 : ∀ z, θ z ≠ 0)
    (hθimm : ∀ (z v : Fin d → ℂ) (c : ℂ), fderiv ℂ θ z v = c • θ z → v = 0)
    (hwd : ∀ z w, z - w ∈ Λ → projPoint N (θ z) = projPoint N (θ w)) :
    letI := smoothSchemePointCharts (X := projectiveOver N)
      (smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N)
    ∀ q : Torus Λ, Function.Injective
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) (lift Λ (fun z => projPoint N (θ z)) hwd) q) := by
  let := smoothSchemePointCharts (X := projectiveOver N)
    (smoothOfRelativeDimension_projectiveSpaceToSpec ℂ N)
  intro q
  obtain ⟨y, rfl⟩ := proj_surjective Λ q
  set φ := lift Λ (fun z => projPoint N (θ z)) hwd with φ_def
  have hφ : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) φ (proj Λ y) :=
    (contMDiff_lift_projPoint Λ θ hθ hθ0 hwd (proj Λ y)).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (proj Λ) y :=
    (contMDiff_proj Λ y).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hφ hp
  obtain ⟨e, he⟩ := (isLocalDiffeomorph_proj Λ y).isInvertible_mfderiv (by simp)
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hev : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (proj Λ) y (e.symm w) = w := by
    rw [← he]
    exact e.apply_symm_apply w
  have h1 : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) φ (proj Λ y)
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (proj Λ) y (e.symm w)) = 0 := by
    rw [hev]
    exact hw
  have h2 : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) (φ ∘ proj Λ) y (e.symm w) = 0 := by
    rw [hcomp]
    exact h1
  obtain ⟨c, hc⟩ := exists_fderiv_eq_smul_of_mfderiv_projPoint_comp (hθ y) (hθ0 y) (e.symm w) h2
  have hv : e.symm w = 0 := hθimm y _ c hc
  rw [← e.apply_symm_apply w, hv, map_zero]

end ThetaMap

/-- Riemann's theorem in its variety form follows from Lefschetz's embedding theorem
(`ComplexTorusThetaEmbeddingStatement`), Chow's theorem for compact complex submanifolds of
projective space (`ProjectiveSubmanifoldAlgebraicityStatement`) and the analyticity of
holomorphic functions of several complex variables (`HolomorphicAnalyticStatement`). -/
theorem complexTorusVarietyStatement_of_thetaEmbedding
    (hA : ComplexTorusThetaEmbeddingStatement)
    (hB : ProjectiveSubmanifoldAlgebraicityStatement)
    (hC : Langlands.Analysis.SeveralComplex.HolomorphicAnalyticStatement) :
    ComplexTorusVarietyStatement := by
  intro d Λ _ _ hR
  obtain ⟨N, θ, hθd, hθ0, hθΛ, hθimm⟩ := hA d Λ hR
  have hθ : ∀ z, ContDiffAt ℂ ω θ z := contDiffAt_of_differentiable hC hθd
  have hwd : ∀ z w, z - w ∈ Λ → projPoint N (θ z) = projPoint N (θ w) := fun z w h =>
    (projPoint_eq_projPoint_iff N (hθ0 z) (hθ0 w)).mpr ((hθΛ z w).mpr h)
  have hinj : Function.Injective (lift Λ (fun z => projPoint N (θ z)) hwd) := by
    intro q q' hqq'
    obtain ⟨z, rfl⟩ := proj_surjective Λ q
    obtain ⟨w, rfl⟩ := proj_surjective Λ q'
    rw [proj_eq_iff, ← hθΛ]
    exact (projPoint_eq_projPoint_iff N (hθ0 z) (hθ0 w)).mp hqq'
  obtain ⟨X, hX, i, hprop, -, ψ, -⟩ := hB N d (Torus Λ)
    (lift Λ (fun z => projPoint N (θ z)) hwd) (contMDiff_lift_projPoint Λ θ hθ hθ0 hwd) hinj
    (injective_mfderiv_lift_projPoint Λ θ hθ hθ0 hθimm hwd)
  let := smoothSchemePointCharts hX
  refine ⟨X, hX, hprop, ⟨
    { toFun := fun z => ψ (proj Λ z)
      isLocalDiffeomorph := ?_
      surjective := ψ.surjective.comp (proj_surjective Λ)
      eq_iff := fun x y => ψ.injective.eq_iff.trans (proj_eq_iff Λ x y) }⟩⟩
  intro z
  exact (isLocalDiffeomorph_proj Λ z).comp (hg := ψ.isLocalDiffeomorph (proj Λ z))

end Langlands.AbelianScheme
