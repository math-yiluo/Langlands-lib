import Langlands.AlgebraicGeometry.PointTopology.SchemeClosedPointProofs
import Langlands.Cohomology.ArtinComparison.LocallyFreeUnderPullback
import Langlands.Cohomology.ArtinComparison.ProjectiveClosedSubschemeDirectImageCoherent
import Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeQuotient

/-! # Holomorphic vector bundles on projective schemes from Theorem A on projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))}

/-- If the map of complex points is inducing, the counit of the adjunction between inverse and
direct image of holomorphic modules is surjective on the sections over every open set: each open
set is the preimage of an open set of the target, over which the counit has the unit as a section
by a triangle identity. -/
theorem complexModulePullbackPushforward_counit_surjective (f : X ⟶ Y)
    (hf : IsInducing (complexPointMap f)) (M : SheafOfModules.{0} (complexHolomorphicRings X))
    (U : Opens (complexPoints X)) :
    Function.Surjective
      (((complexModulePullbackPushforwardAdjunction f).counit.app M).val.app (op U)) := by
  obtain ⟨V, hV⟩ : ∃ V : Opens (complexPoints Y), (Opens.map (complexPointMap f)).obj V = U := by
    obtain ⟨V, hVo, hVU⟩ := hf.isOpen_iff.mp U.isOpen
    exact ⟨⟨V, hVo⟩, Opens.ext hVU⟩
  subst hV
  intro s
  let adj := complexModulePullbackPushforwardAdjunction f
  refine ⟨(adj.unit.app ((complexModulePushforward f).obj M)).val.app (op V) s, ?_⟩
  have h := congrArg (fun φ ↦ φ.val.app (op V) s) (adj.right_triangle_components M)
  exact h

/-- If the map of complex points is inducing, the counit of the adjunction between inverse and
direct image of holomorphic modules is an epimorphism. -/
theorem epi_complexModulePullbackPushforward_counit (f : X ⟶ Y)
    (hf : IsInducing (complexPointMap f)) (M : SheafOfModules.{0} (complexHolomorphicRings X)) :
    Epi ((complexModulePullbackPushforwardAdjunction f).counit.app M) := by
  apply (SheafOfModules.forget _).epi_of_epi_map
  apply PresheafOfModules.epi_of_surjective
  intro U
  exact complexModulePullbackPushforward_counit_surjective f hf M U.unop

/-- A closed immersion of complex schemes induces an inducing map (indeed an embedding) of
complex points. -/
theorem isInducing_complexPointMap_of_isClosedImmersion (f : X ⟶ Y) [IsClosedImmersion f.left] :
    IsInducing (complexPointMap f) := by
  let : TopologicalSpace (Langlands.AlgebraicGeometry.PointTopology.RingPoint ℂ X ℂ) :=
    Langlands.AlgebraicGeometry.PointTopology.schemePointTopology ℂ X ℂ
  let : TopologicalSpace (Langlands.AlgebraicGeometry.PointTopology.RingPoint ℂ Y ℂ) :=
    Langlands.AlgebraicGeometry.PointTopology.schemePointTopology ℂ Y ℂ
  exact (Langlands.AlgebraicGeometry.PointTopology.isEmbedding_schemeClosedPointMap ℂ ℂ f).isInducing

/-- **Holomorphic vector bundles on reduced projective complex schemes from Theorem A on
projective space.** If every coherent analytic sheaf on `ℙⁿ(ℂ)` is a quotient of an analytified
algebraic vector bundle, and the extension by zero of every holomorphic vector bundle on the
complex points of a reduced closed subscheme of `ℙⁿ` is coherent, then every holomorphic vector
bundle on a reduced H-projective complex scheme is a quotient of an analytified algebraic vector
bundle. -/
def ProjectiveAnalyticLocallyFreeQuotientReductionStatement : Prop :=
  ProjectiveSpaceAnalyticCoherentQuotientStatement →
    ProjectiveClosedSubschemeDirectImageCoherentStatement →
      ProjectiveAnalyticLocallyFreeQuotientStatement

set_option backward.isDefEq.respectTransparency.types false in
/-- Theorem A on `ℙⁿ(ℂ)` and coherence of extensions by zero imply that holomorphic vector
bundles on reduced H-projective complex schemes are quotients of analytified algebraic vector
bundles: pull back along a closed immersion `j : X ⟶ ℙⁿ` an epimorphism onto `j_* M` and compose
with the counit `j^* j_* M ⟶ M`. -/
theorem projectiveAnalyticLocallyFreeQuotientReduction :
    ProjectiveAnalyticLocallyFreeQuotientReductionStatement := by
  intro hA hC X _ hX M hM
  obtain ⟨n, i, hi, hcomp⟩ := hX
  let j : X ⟶ complexProjectiveSpace n complexBasePoint :=
    Over.homMk i (by simpa [complexProjectiveSpace] using hcomp)
  have : IsClosedImmersion j.left := hi
  obtain ⟨E, p, hE, hp⟩ := hA n _ (hC n X j hi M hM)
  have hε := epi_complexModulePullbackPushforward_counit j
    (isInducing_complexPointMap_of_isClosedImmersion j) M
  have : (complexModulePullback j).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (complexModulePullbackPushforwardAdjunction j)
  refine ⟨(Scheme.Modules.pullback j.left).obj E,
    (complexModulePullbackAnalytificationIso j).hom.app E ≫ (complexModulePullback j).map p ≫
      (complexModulePullbackPushforwardAdjunction j).counit.app M, ?_, ?_⟩
  · exact IsFiniteLocallyFreeModule.pullback _ hE
  · infer_instance

end Langlands.Cohomology.ArtinComparison
