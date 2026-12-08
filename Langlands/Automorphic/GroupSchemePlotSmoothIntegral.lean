import Langlands.Automorphic.GroupSchemeAdelicUniformGrowth
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral

/-! # Integration of archimedean smooth slices and their enveloping derivatives -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.GroupScheme Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Geometry.Manifold

/-- Local integrable bounds and measurability for all enveloping derivatives
permit integration of a family of archimedean smooth functions. The integral is
smooth and every enveloping operator commutes with the integral. -/
def PlotSmoothIntegralStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (d : ℕ) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (Ω : Type v) [MeasurableSpace Ω] (ν : Measure Ω)
    (f : Ω → InfinitePlotSmoothFunctions F G),
    (∀ D : AdelicEnvelopingAlgebra F G hsmooth, ∀ x : InfiniteAdelicGroupPoints F G,
      AEStronglyMeasurable
        (fun q => (plotSmoothEnvelopingAction F G hsmooth hcalc D (f q)).val x) ν) →
    (∀ D : AdelicEnvelopingAlgebra F G hsmooth, ∀ x : InfiniteAdelicGroupPoints F G,
      ∃ U ∈ 𝓝 x, ∃ bound : Ω → ℝ, Integrable bound ν ∧ ∀ q, ∀ y ∈ U,
        ‖(plotSmoothEnvelopingAction F G hsmooth hcalc D (f q)).val y‖ ≤ bound q) →
    ∃ h : InfinitePlotSmoothFunctions F G,
      ∀ D : AdelicEnvelopingAlgebra F G hsmooth, ∀ x : InfiniteAdelicGroupPoints F G,
        (plotSmoothEnvelopingAction F G hsmooth hcalc D h).val x =
          ∫ q, (plotSmoothEnvelopingAction F G hsmooth hcalc D (f q)).val x ∂ν

theorem plotSmoothIntegral : PlotSmoothIntegralStatement.{u, v} := by
  intro F _ _ G _ d hsmooth hcalc Ω _ ν f hmeas hdom
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  let Z := AdelicEnvelopingAlgebra F G hsmooth
  let V := InfinitePlotSmoothFunctions F G
  let A := plotSmoothEnvelopingAction F G hsmooth hcalc
  let u (D : Z) (q : Ω) : InfiniteAdelicGroupPoints F G → ℂ := (A D (f q)).val
  let gen (X : smoothModel F d) : Z := UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)
  have hs (D : Z) (q : Ω) : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ (u D q) :=
    (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (A D (f q)).property
  have hgen (X : smoothModel F d) : A (gen X) = plotSmoothDifferential F G hsmooth X :=
    plotSmoothEnvelopingAction_real_generator F G hsmooth hcalc X
  have hder (D : Z) (q : Ω) (X : smoothModel F d) :
      groupDirectionalValue 𝓘(ℝ, smoothModel F d) X (u D q) = u (gen X * D) q := by
    change (plotSmoothDifferential F G hsmooth X (A D (f q))).val = (A (gen X * D) (f q)).val
    rw [map_mul, Module.End.mul_apply, hgen]
  obtain ⟨hsIntegral, hderIntegral⟩ :=
    contMDiff_integral_of_dominated_invariantDerivatives (f := u)
      (fun X D => gen X * D) hs hder hmeas hdom
  have hInt (D : Z) (x : InfiniteAdelicGroupPoints F G) : Integrable (fun q => u D q x) ν := by
    obtain ⟨U, hU, bound, hInt, hBound⟩ := hdom D x
    exact hInt.mono' (hmeas D x)
      (Eventually.of_forall fun q => hBound q x (mem_of_mem_nhds hU))
  let H : Z →ₗ[ℂ] V :=
    { toFun := fun D => ⟨fun x => ∫ q, u D q x ∂ν,
        (isPlotSmooth_iff_contMDiff F G hsmooth _).mpr (hsIntegral D)⟩
      map_add' := by
        intro D D'
        apply Subtype.ext
        funext x
        change (∫ q, u (D + D') q x ∂ν) = (∫ q, u D q x ∂ν) + ∫ q, u D' q x ∂ν
        have hu (q : Ω) : u (D + D') q x = u D q x + u D' q x := by
          dsimp only [u]
          rw [map_add, LinearMap.add_apply]
          rfl
        simp only [hu, integral_add (hInt D x) (hInt D' x)]
      map_smul' := by
        intro c D
        apply Subtype.ext
        funext x
        change (∫ q, u (c • D) q x ∂ν) = c • (∫ q, u D q x ∂ν)
        have hu (q : Ω) : u (c • D) q x = c • u D q x := by
          dsimp only [u]
          rw [map_smul, LinearMap.smul_apply]
          rfl
        simp only [hu, integral_smul] }
  have hreal (X : smoothModel F d) (D : Z) : A (gen X) (H D) = H (gen X * D) := by
    rw [hgen]
    exact Subtype.ext (hderIntegral D X)
  have hcomm (D D' : Z) : A D (H D') = H (D * D') := by
    obtain ⟨z, rfl⟩ := RingCon.mkₐ_surjective (α := ℂ)
      (UniversalEnvelopingAlgebra.ringCon ℂ
        (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G))) D
    induction z using TensorAlgebra.induction generalizing D' with
    | algebraMap c =>
      change A (algebraMap ℂ Z c) (H D') = H (algebraMap ℂ Z c * D')
      rw [A.commutes, Module.algebraMap_end_apply, ← Algebra.smul_def, H.map_smul]
    | «ι» X =>
      change A (UniversalEnvelopingAlgebra.ι ℂ X) (H D') = H (UniversalEnvelopingAlgebra.ι ℂ X * D')
      induction X using TensorProduct.inductionOn with
      | tmul c X =>
        have hscalar : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hscalar, map_smul, map_smul, LinearMap.smul_apply, smul_mul_assoc, H.map_smul]
        exact congrArg (c • ·) (hreal X D')
      | add X Y hX hY =>
        simp only [map_add, LinearMap.add_apply, add_mul, hX, hY]
    | mul z z' hz hz' =>
      simp only [map_mul, Module.End.mul_apply, hz', hz, mul_assoc]
    | add z z' hz hz' =>
      simp only [map_add, LinearMap.add_apply, add_mul, hz, hz']
  refine ⟨H 1, fun D x => ?_⟩
  change (A D (H 1)).val x = _
  rw [hcomm, mul_one]
  rfl

end Langlands.Automorphic.GroupSchemeFunctions
