import Langlands.Stabilization.Global.HeckeMultiplicity

/-! # The canonical action on a chosen copy in an ordinary Hecke fibre -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

section Continuity

variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A norm-preserving action with continuous orbits is jointly continuous. -/
theorem isContinuousRepresentation_of_norm_eq (π : G →* (E →L[ℂ] E))
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => π g x) :
    IsContinuousRepresentation π := by
  unfold IsContinuousRepresentation
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, v₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun p : G × E => ‖p.2 - v₀‖) (nhds (g₀, v₀)) (nhds 0) := by
    have hcont : Continuous (fun p : G × E => ‖p.2 - v₀‖) :=
      (continuous_snd.sub continuous_const).norm
    simpa using hcont.tendsto (g₀, v₀)
  have h2 : Filter.Tendsto (fun p : G × E => ‖π p.1 v₀ - π g₀ v₀‖) (nhds (g₀, v₀)) (nhds 0) := by
    have hcont : Continuous (fun p : G × E => ‖π p.1 v₀ - π g₀ v₀‖) :=
      (((hc v₀).comp continuous_fst).sub continuous_const).norm
    simpa using hcont.tendsto (g₀, v₀)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) (by simpa using h1.add h2)
  calc ‖π p.1 p.2 - π g₀ v₀‖ = ‖π p.1 (p.2 - v₀) + (π p.1 v₀ - π g₀ v₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖π p.1 (p.2 - v₀)‖ + ‖π p.1 v₀ - π g₀ v₀‖ := norm_add_le _ _
    _ = ‖p.2 - v₀‖ + ‖π p.1 v₀ - π g₀ v₀‖ := by rw [hn]

end Continuity

namespace HeckeDiscrete
variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X)

/-- The canonical action of the full adelic group restricted to the chosen copy. -/
def copyAction (a : D.Parts) :
    AdelicGroupPoints F X.G →* ((D.copyOf a).space →L[ℂ] (D.copyOf a).space) :=
  IsotypicTrace.restrictAction (boundedAction (D.regular.model a).ρ (D.regular.model a).isometry)
    (D.copyOf a).space ((D.copyOf a).invariant (D.regular.model a).isometry)

theorem copyAction_apply (a : D.Parts) (g : AdelicGroupPoints F X.G)
    (x : (D.copyOf a).space) : (D.copyAction a g x).val = D.regular.ρ g x.val :=
  rfl

theorem norm_copyAction (a : D.Parts) (g : AdelicGroupPoints F X.G)
    (x : (D.copyOf a).space) : ‖D.copyAction a g x‖ = ‖x‖ :=
  D.regular.isometry g x.val

theorem continuous_copyAction (a : D.Parts) (x : (D.copyOf a).space) :
    Continuous fun g => D.copyAction a g x :=
  continuous_induced_rng.mpr (D.regular.continuous x.val)

theorem integrable_copyAction (a : D.Parts) (f : X.D.space) (x : (D.copyOf a).space) :
    Integrable (fun g => f.val g • D.copyAction a g x)
      (Measure.haar : Measure (AdelicGroupPoints F X.G)) :=
  isometricActionIntegrand_integrable Measure.haar (D.copyAction a) (D.norm_copyAction a)
    (fun y => (D.continuous_copyAction a y).aestronglyMeasurable) f.val (D.test f) x

/-- The compression of the integrated canonical action to the chosen copy is the
integral of the restricted action. -/
theorem copyOp_apply (a : D.Parts) (f : X.D.space) (x : (D.copyOf a).space) :
    D.copyOp a f x = ∫ g, f.val g • D.copyAction a g x ∂Measure.haar := by
  have hi : canonicalIntegratedAction F X.G D.reductive f.val (D.test f) x.val =
      (∫ g, f.val g • D.copyAction a g x ∂Measure.haar).val := by
    refine (L2Factorization.canonicalIntegratedAction_apply ..).trans ?_
    exact (D.copyOf a).space.subtypeL.integral_comp_comm (D.integrable_copyAction a f x)
  change (D.copyOf a).space.orthogonalProjectionOnto
    (canonicalIntegratedAction F X.G D.reductive f.val (D.test f) x.val) = _
  rw [hi]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

/-- The chosen copy with its restricted action and the compressed integrated
operators of the tests in a symmetric Hecke space. Trace class of these operators
is the hypothesis `ht`. -/
def copyTestAction (a : D.Parts) (σ : HeckeData.Symmetries F X.G)
    (ht : ∀ f : X.D.space, IsTraceClass (D.copyOp a f)) :
    TestAction.{0} (volume X) (X.D.symmetric σ) where
  V := (D.copyOf a).space
  π := D.copyAction a
  continuous := isContinuousRepresentation_of_norm_eq _ (D.norm_copyAction a)
    (D.continuous_copyAction a)
  act f := D.copyOp a ⟨f.val, f.property.1⟩
  integrable f x := D.integrable_copyAction a ⟨f.val, f.property.1⟩ x
  integrated f x := D.copyOp_apply a ⟨f.val, f.property.1⟩ x
  traceClass f := ht ⟨f.val, f.property.1⟩

/-- The restricted action realizes the chosen copy: it is topologically irreducible,
the identity intertwines it with the canonical action, and its traces are the
single-copy characters. -/
theorem realizes_copyTestAction (a : D.Parts) (σ : HeckeData.Symmetries F X.G)
    (ht : ∀ f : X.D.space, IsTraceClass (D.copyOp a f)) :
    D.Realizes a σ (D.copyTestAction a σ ht) :=
  ⟨L2Factorization.restrictAction_isTopologicallyIrreducible
      (boundedAction (D.regular.model a).ρ (D.regular.model a).isometry) (D.copyOf a).space
      ((D.copyOf a).invariant (D.regular.model a).isometry)
      ((D.copyOf a).minimal (D.regular.model a).isometry)
      (D.copyOf a).point (D.copyOf a).norm_point,
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩, fun _ => rfl⟩

end HeckeDiscrete

end Langlands.Stabilization.Global
