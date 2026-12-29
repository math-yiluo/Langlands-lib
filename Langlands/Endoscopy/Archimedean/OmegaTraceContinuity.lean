import Langlands.Endoscopy.Archimedean.OmegaRepresentation
import Langlands.Endoscopy.GeometricTransfer.ArchStageTopology

/-! # Twisted traces on the locally convex space of tests -/

noncomputable section
open Langlands.RealReductive MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Langlands.Endoscopy.Archimedean

open GeometricTransfer

universe u v w d

namespace OmegaRepresentation

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
  {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (B : TwistedSpace G X)

/-- Pass from group coordinates based at `δ` to functions on the torsor. -/
def fromChart (δ : X) : GlobalTestFunction R ≃ₗ[ℂ] tests R B := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let e := Equiv.ofBijective _ (B.left_bijective δ)
  refine
    { toFun := fun f => ⟨f.val ∘ e.symm, ?_⟩
      invFun := fun f => ⟨fun g => f.val (B.left g δ), f.property δ⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => Subtype.ext (funext fun g => congrArg f.val (e.symm_apply_apply g))
      right_inv := fun f => Subtype.ext (funext fun x => congrArg f.val (e.apply_symm_apply x)) }
  intro ε
  obtain ⟨a, rfl⟩ := (B.left_bijective δ).surjective ε
  have he : (fun g => (f.val ∘ e.symm) (B.left g (B.left a δ))) = f.val ∘ (· * a) := by
    funext g
    rw [← B.mul_left]
    exact congrArg f.val (e.symm_apply_apply _)
  rw [he]
  have hs : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f.val := f.property.1
  exact ⟨hs.comp contMDiff_mul_right, f.property.2.comp_homeomorph (Homeomorph.mulRight a)⟩

/-- Locally convex inductive limit of smooth functions of compact support. -/
@[instance_reducible] def chartTopology : TopologicalSpace (GlobalTestFunction R) :=
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  (ArchTest.source 𝓘(ℝ, R.lieAlgebra) G).topology

/-- Fixed compact support in group coordinates. -/
def chartStage (K : Compacts G) : Submodule ℂ (GlobalTestFunction R) :=
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  (ArchTest.source 𝓘(ℝ, R.lieAlgebra) G).stage K

/-- Uniform convergence of all invariant derivatives on compact sets. -/
@[instance_reducible] def chartUniform (K : Compacts G) : UniformSpace (chartStage R K) :=
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  (ArchTest.source 𝓘(ℝ, R.lieAlgebra) G).stageUniform K

end OmegaRepresentation

open OmegaRepresentation

/-- The stages are Baire and traces defined on all tests are continuous in
any group coordinates in which they are represented by the trace integral. -/
def OmegaTraceContinuityStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G),
    (∀ K : Compacts G,
      @IsUniformAddGroup (chartStage R K) (chartUniform R K) _ ∧
      @ContinuousSMul ℂ (chartStage R K) _ _ (chartUniform R K).toTopologicalSpace ∧
      @BaireSpace (chartStage R K) (chartUniform R K).toTopologicalSpace) ∧
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      {X : Type v} {B : TwistedSpace G X} (δ : X) {χ : G →* ℂ}
      (π : OmegaRepresentation.{u,v,w} B χ) (D : tests R B →ₗ[ℂ] ℂ),
      (∀ f : tests R B, π.HasTrace δ μ f.val (D f)) →
      Continuous[chartTopology R, _] (D ∘ fromChart R B δ)

end Langlands.Endoscopy.Archimedean
