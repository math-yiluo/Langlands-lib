import Langlands.Endoscopy.GeometricTransfer.ArchTest

/-! # Joint continuity of differentiated families of archimedean tests -/

noncomputable section
open Langlands.Archimedean Langlands.Analysis Langlands.Geometry.Manifold TopologicalSpace
open scoped Topology Manifold ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  {B : Type*} [TopologicalSpace B] {p : G → B} {P : Type*} [TopologicalSpace P]

/-- Joint continuity of every iterated derivative in the parameter and group point. -/
def ContinuousWords (f : P → smoothFunctions (G := G) I) : Prop :=
  ∀ w, Continuous fun z : P × G => (word I w (f z.1)).val z.2

variable {f g : P → smoothFunctions (G := G) I}

theorem ContinuousWords.add (hf : ContinuousWords f) (hg : ContinuousWords g) :
    ContinuousWords (fun t => f t + g t) := by
  intro w
  simp only [map_add]
  exact (hf w).add (hg w)

theorem ContinuousWords.smul (hf : ContinuousWords f) (a : ℂ) :
    ContinuousWords (fun t => a • f t) := by
  intro w
  simp only [map_smul]
  exact continuous_const.mul (hf w)

theorem word_append (w v : List (GroupLieAlgebra I G)) (f : smoothFunctions (G := G) I) :
    word I (w ++ v) f = word I w (word I v f) := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    change direction I X (word I (w ++ v) f) = direction I X (word I w (word I v f))
    rw [ih]

theorem ContinuousWords.direction (hf : ContinuousWords f) (X : GroupLieAlgebra I G) :
    ContinuousWords (fun t => ArchTest.direction I X (f t)) := by
  intro w
  have h := hf (w ++ [X])
  simp only [word_append] at h
  exact h

namespace Space
variable (A : Space I G p)

/-- Evaluate an arbitrary Lie derivative as a continuous function of the test
with values in the compact-open space of continuous functions. -/
def wordMap (w : List (GroupLieAlgebra I G)) : A.tests →ₗ[ℂ] C(G, ℂ) where
  toFun f := ⟨(word I w (A.smoothMap f)).val,
    (show ContMDiff I 𝓘(ℝ, ℂ) ∞ (word I w (A.smoothMap f)).val from
      (word I w (A.smoothMap f)).property).continuous⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    simp only [map_add]
    rfl
  map_smul' a f := by
    apply ContinuousMap.ext
    intro x
    simp only [map_smul]
    rfl

theorem continuous_wordMap (w : List (GroupLieAlgebra I G)) :
    Continuous[A.topology, _] (A.wordMap w) := by
  let := A.topology
  apply continuous_iff_continuousAt.mpr
  intro f
  apply (ContinuousMap.tendsto_compactOpen_iff_forall _ _).mpr
  intro K hK
  let L : Compacts G := ⟨K, hK⟩
  have h : Continuous fun f : A.tests => A.derivatives f w L :=
    (continuous_apply L).comp ((continuous_apply w).comp A.continuous_derivatives)
  exact h.continuousAt

theorem continuousWords [LocallyCompactSpace G] :
    letI := A.topology
    ContinuousWords A.smoothMap := by
  let := A.topology
  intro w
  exact ((A.continuous_wordMap w).comp continuous_fst).eval continuous_snd

/-- For a fixed support bound, continuity of every differentiated family
in the two variables gives continuity into the corresponding stage. -/
theorem stage_continuous (K : Compacts B) (u : P → A.stage K)
    (hu : ContinuousWords (fun t => A.smoothMap (u t).val)) :
    Continuous[_, A.stageTopology K] u := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro w
  apply continuous_pi
  intro L
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (hu w).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [Group G'] [TopologicalSpace G'] [ChartedSpace H' G'] [LieGroup I' ∞ G']
  {B' : Type*} [TopologicalSpace B'] {p' : G' → B'} (D : Space I' G' p')

/-- A compact support bound and joint continuity for every output derivative suffice
for continuity of a linear map of the locally convex inductive limits. -/
theorem continuous_of_words (L : A.tests →ₗ[ℂ] D.tests)
    (hb : ∀ K, ∃ K', ∀ f ∈ A.stage K, L f ∈ D.stage K')
    (hw : letI := A.topology
          ContinuousWords (fun f => D.smoothMap (L f))) :
    Continuous[A.topology, D.topology] L := by
  let := D.topology
  let := D.addGroup
  let := D.smul
  let := D.locallyConvex
  refine (A.continuous_iff L).mpr fun K => ?_
  obtain ⟨K', he⟩ := hb K
  let := A.topology
  let := A.stageTopology K
  let := D.stageTopology K'
  let u : A.stage K → D.stage K' := fun f => ⟨L f.val, he f.val f.property⟩
  refine (D.inclusion_continuous K').comp (D.stage_continuous K' u ?_)
  intro w
  exact (hw w).comp (((A.inclusion_continuous K).comp continuous_fst).prodMk continuous_snd)

end Space
end Langlands.Endoscopy.GeometricTransfer.ArchTest
