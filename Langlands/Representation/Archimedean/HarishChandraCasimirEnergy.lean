import Langlands.Representation.Archimedean.HarishChandraCasimirTrace

/-! # Haar integration by parts for the Casimir test operator -/

open Function MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "Test" => ManifoldTestFunction I G

omit [FiniteDimensional ℝ E] in
private theorem leftRegularDirectionalValue_mul (X : 𝔤) (f g : Test) (a : G) :
    leftRegularDirectionalValue I X (fun x => f.val x * g.val x) a =
      leftRegularDirectionalValue I X f a * g.val a + f.val a * leftRegularDirectionalValue I X g a := by
  let k (x : G) := x⁻¹ * a
  have hk : ContMDiff I I ∞ k := (contMDiff_inv I ∞).mul contMDiff_const
  have hf := (f.contMDiff.comp hk).mdifferentiable (by simp) 1
  have hg := (g.contMDiff.comp hk).mdifferentiable (by simp) 1
  have hd := (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv
  have hdX := congrArg (fun L : E →L[ℝ] ℂ => L X) hd
  let F' : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) (f.val ∘ k) 1
  let G' : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) (g.val ∘ k) 1
  simp only [leftRegularDirectionalValue_eq]
  change (mfderiv I 𝓘(ℝ, ℂ) ((f.val ∘ k) * (g.val ∘ k)) 1) X =
    F' X * g.val a + f.val a * G' X
  refine hdX.trans ?_
  change f.val (k 1) * G' X + g.val (k 1) * F' X = _
  simp only [k, inv_one, one_mul]
  ring

variable [I.Boundaryless] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

private theorem integral_leftRegularTestDerivative_eq_zero (X : 𝔤) (f : Test) :
    (∫ g, (leftRegularTestDerivative I X f : G → ℂ) g ∂μ) = 0 := by
  let π : G →* (ℂ →L[ℂ] ℂ) := 1
  have hπ : IsContinuousRepresentation π := by
    change Continuous (fun p : G × ℂ => p.2)
    exact continuous_snd
  have hzero (v : ℂ) : lieDerivative I π X v = 0 := by
    change (mfderiv I 𝓘(ℝ, ℂ) (fun _ : G => v) 1) X = 0
    rw [mfderiv_const]
    rfl
  have h := integratedManifoldTestAction_leftRegularTestDerivative I π hπ μ X f 1
  rw [hzero, integratedManifoldTestAction_apply] at h
  change (∫ g, (leftRegularTestDerivative I X f : G → ℂ) g • (1 : ℂ) ∂μ) = 0 at h
  simpa only [smul_eq_mul, mul_one] using h

omit [FiniteDimensional ℝ E] [Group G] [LieGroup I ∞ G] [I.Boundaryless] [T2Space G]
  [SecondCountableTopology G] [μ.IsMulLeftInvariant] in
private theorem integrable_manifoldTestProduct (f g : Test) :
    Integrable (fun x => f.val x * g.val x) μ :=
  (f.contMDiff.continuous.mul g.contMDiff.continuous).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

/-- Left regular test differentiation is skew for the bilinear Haar pairing. -/
theorem integral_leftRegularTestDerivative_mul (X : 𝔤) (f g : Test) :
    (∫ x, (leftRegularTestDerivative I X f).val x * g.val x ∂μ) =
      -(∫ x, f.val x * (leftRegularTestDerivative I X g).val x ∂μ) := by
  have hmul : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × ℂ => p.1 * p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2)).contMDiff
  let u : Test := ⟨fun x => f.val x * g.val x, hmul.comp (f.contMDiff.prodMk g.contMDiff),
    f.hasCompactSupport.mul_right⟩
  have hEq : (leftRegularTestDerivative I X u : G → ℂ) = fun x =>
      (leftRegularTestDerivative I X f).val x * g.val x +
        f.val x * (leftRegularTestDerivative I X g).val x :=
    funext fun x => leftRegularDirectionalValue_mul I X f g x
  have h₀ := integral_leftRegularTestDerivative_eq_zero I μ X u
  rw [hEq, integral_add (integrable_manifoldTestProduct I μ (leftRegularTestDerivative I X f) g)
    (integrable_manifoldTestProduct I μ f (leftRegularTestDerivative I X g))] at h₀
  exact eq_neg_of_add_eq_zero_left h₀

/-- The first-derivative pairing associated with the Casimir operator. -/
def leftCasimirEnergy (hclass : IsHarishChandraClass (G := G) I) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ 𝔤) (f g : Test) (x : G) : ℂ :=
  ∑ i, leftRegularDirectionalValue I ((harishChandraInvariantForm I hclass).dualBasis
    (harishChandraInvariantForm_nondegenerate I hclass) b i) f x *
      leftRegularDirectionalValue I (b i) g x

/-- The bilinear weak form of the Casimir is the negative of its
    first-derivative pairing. -/
theorem integral_leftCasimirTestAction_mul (hclass : IsHarishChandraClass (G := G) I)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤) (f g : Test) :
    (∫ x, (leftCasimirTestAction I hclass f).val x * g.val x ∂μ) =
      -(∫ x, leftCasimirEnergy I hclass b f g x ∂μ) := by
  let d := (harishChandraInvariantForm I hclass).dualBasis
    (harishChandraInvariantForm_nondegenerate I hclass) b
  let F (i : ι) := leftRegularTestDerivative I (d i) f
  let G' (i : ι) := leftRegularTestDerivative I (b i) g
  let C (i : ι) := leftRegularTestDerivative I (b i) (F i)
  have hC : leftCasimirTestAction I hclass f = ∑ i, C i := leftCasimirTestAction_eq_sum I hclass b f
  have hE (x : G) : leftCasimirEnergy I hclass b f g x = ∑ i, (F i).val x * (G' i).val x := rfl
  have hsum (x : G) : ((∑ i, C i : Test) : G → ℂ) x * g.val x =
      ∑ i, (C i).val x * g.val x := by
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_mul]
  rw [hC]
  simp_rw [hsum, hE]
  rw [integral_finsetSum _ (fun i _ => integrable_manifoldTestProduct I μ (C i) g),
    integral_finsetSum _ (fun i _ => integrable_manifoldTestProduct I μ (F i) (G' i))]
  simp_rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    integral_leftRegularTestDerivative_mul I μ (b i) (F i) g

end Langlands.Archimedean
