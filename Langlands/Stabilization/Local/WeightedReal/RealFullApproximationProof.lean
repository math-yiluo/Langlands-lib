import Langlands.Stabilization.Local.WeightedReal.RealFullApproximation
import Langlands.Stabilization.Local.WeightedReal.GermTranslationProof

/-! # Proof of full-Levi approximation and uniqueness -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GMFamily Langlands.GroupScheme Langlands.Endoscopy
open GeometricTransfer SimultaneousTransfer ArchTest
open scoped CategoryTheory.MonObj TensorProduct ContDiff Manifold
  SimultaneousTransfer.PointInstances Transfer.Archimedean GeometricTransfer.RealStable

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E)

private lemma compare_constant {f g k : regular R a → ℂ} (hg : WeaklyEquivalent R a g k) :
    WeaklyEquivalent R a f k ↔ WeaklyEquivalent R a f g := by
  unfold WeaklyEquivalent at *
  have hneg : WeaklyZero R a (k - g) := by
    obtain ⟨r, hr, h⟩ := hg
    refine ⟨r, hr, fun c hc => ?_⟩
    rw [← neg_sub g k]
    exact (h c hc).neg_left
  exact ⟨fun h => by simpa only [sub_add_sub_cancel] using h.add hneg,
    fun h => by simpa only [sub_add_sub_cancel] using h.add hg⟩

private lemma full_law (A : ArchOrbital.{0,0,0}) (T : a → A.tests.Test → A.tests.Test)
    (hconst : ∀ (d : A.Q →L[ℂ] ℂ) (f : A.tests.Test),
      WeaklyEquivalent R a (fun H => d (A.proj (T H.val f))) (fun _ => d (A.proj f)))
    (hdet : ∀ (D : Submodule ℂ (A.Q →L[ℂ] ℂ)) (z w : logFunctions R a ⊗[ℂ] D),
      toTensorGerm R a D z = toTensorGerm R a D w ↔
      ∀ f : A.tests.Test, WeaklyEquivalent R a
        (fun H => (evalLift R a D H z).val (A.proj (T H.val f)))
        (fun H => (evalLift R a D H w).val (A.proj (T H.val f)))) :
    FullGermLaw R a A T := by
  intro D
  have hc (d : D) (z : logFunctions R a ⊗[ℂ] D) : FullExpansion R a A T D d z ↔
      toTensorGerm R a D z = toTensorGerm R a D (1 ⊗ₜ[ℂ] d) := by
    rw [hdet]
    apply forall_congr'
    intro f
    have ev (H : regular R a) : evalLift R a D H (1 ⊗ₜ[ℂ] d) = d := by
      change (1 : ℂ) • d = d
      exact one_smul ℂ d
    simp only [ev]
    exact compare_constant R a (hconst d.val f)
  refine ⟨hc, ?_⟩
  intro D₀ h
  let ξ : D₀ →ₗ[ℂ] GermSpace R a ⊗[ℂ] D := (toTensorGerm R a D).comp
    ((TensorProduct.mk ℂ (logFunctions R a) D 1).comp (Submodule.inclusion h))
  have uniq (ψ) (hψ : IsFullApproximation R a A T h ψ) : ψ = ξ := by
    apply LinearMap.ext
    intro d
    obtain ⟨z, hz, he⟩ := hψ d
    exact hz.symm.trans ((hc _ z).mp he)
  refine ⟨⟨ξ, fun d => ⟨1 ⊗ₜ[ℂ] (Submodule.inclusion h d), rfl, (hc _ _).mpr rfl⟩, uniq⟩, ?_⟩
  intro ψ hψ hR
  have hd : GermDeterminationStatement.{u,0,0,0} R a := germDetermination R a
  obtain ⟨e, he, hi⟩ := (hd.2 hR).2 D
  refine ⟨e, he, ?_⟩
  rw [uniq ψ hψ]
  apply LinearMap.ext
  intro d
  exact (congrArg e (hi (Submodule.inclusion h d))).symm.trans (e.apply_symm_apply _)

private lemma space_law {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Type} [TopologicalSpace G] [ChartedSpace V G] [Group G] [LieGroup 𝓘(ℝ, V) ∞ G]
    {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (p : G →* B) (hp : Continuous p) (U : Space 𝓘(ℝ, V) G p) (h : TranslationStable U)
    {J : Type} (l : HaarFrame.{0}) (F : J → U.tests →ₗ[ℂ] ℂ)
    (b : a → G) (hb : ContMDiff 𝓘(ℝ, a) 𝓘(ℝ, V) ∞ b) (h0 : b 0 = 1)
    (hcen : ∀ H x, Commute (b H) x) :
    ∃ T : a → U.tests → U.tests,
      (∀ H f (x : G), (T H f).val x = f.val (b H * x)) ∧
      FullGermLaw R a (U.orbital l F) T := by
  obtain ⟨he, hc, hd⟩ := ((germTranslation.{u,0,0,0,0,0} R a V G).2 B p hp).2 U h b hb h0 hcen
  let A := U.orbital l F
  refine ⟨fun H => translateTest h (b H), he, full_law R a A _ ?_ ?_⟩
  · intro d f
    exact hc (d.comp A.proj).toLinearMap (d.comp A.proj).continuous f
  · exact hd A.Q A.proj.toLinearMap A.proj.continuous A.proj_surjective

theorem realFullApproximation : RealFullApproximationStatement R a := by
  constructor
  · intro G α c
    let _ := c.affine
    let _ := c.affineHom
    let _ := c.finiteType
    let _ := c.norm
    let _ := c.normedSpace
    let _ := c.charts
    let _ := c.lie
    intro b hb h0 hcen
    have h := (germTranslation.{u,0,0,0,0,0} R a c.V (rationalPoints G)).1
    exact space_law R a (MonoidHom.id (rationalPoints G)) continuous_id
      (source 𝓘(ℝ, c.V) (rationalPoints G)) h measureFrame
      (ArchIntegrals.source c.D c.M c.V c.h) b hb h0 hcen
  · intro Y b hb h0 hcen
    have h := ((germTranslation.{u,0,0,0,0,0} R a Y.W (rationalPoints Y.J)).2
      _ Y.E.project Y.E.continuous_project).1 _ Y.E.includeCenter Y.S.χ
    exact space_law R a Y.E.project Y.E.continuous_project (ArchIntegrals.aux Y.S Y.W) h
      measureFrame (ArchIntegrals.stable Y.S Y.W Y.k Y.T) b hb h0 hcen

end Langlands.Stabilization.Local.WeightedReal.LogGerms
