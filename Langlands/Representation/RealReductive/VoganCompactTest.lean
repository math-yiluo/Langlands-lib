import Langlands.Representation.RealReductive.CompactEnvelopingInductionCompatibleProof
import Langlands.Representation.RealReductive.CompactEnvelopingInductionUniversalProof
import Langlands.Representation.RealReductive.VoganCompactProjection
import Langlands.Representation.RealReductive.VoganMapCohomology
import Langlands.Representation.RealReductive.ZuckermanCochainLifting

/-! # A projective test representing a compact multiplicity space -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCompactType
open Langlands.Archimedean HarishChandraPair ModuleRep Langlands.Algebra CompactEnvelopingInduction
open Langlands.Representation (HasContinuousFiniteOrbits)
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v z w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (τ : VoganCompactType.{u,v,z} R) (X : ModuleRep.{v,u,w} R.harishChandraPair)

/-- The pair module induced algebraically from a compact type. -/
def projectiveModule : ModuleRep.{v,u,max u z} R.harishChandraPair where
  Space := Space τ.module
  groupAction := groupAction τ.module
  lieAction := lieAction τ.module
  isGKModule := (inducedModule R τ.module).compatible

/-- Canonical map of generators in the compact test. -/
def testGenerator : τ.module.Space →ₗ[ℂ] τ.projectiveModule.Space :=
  InducedAlgebraModule.generator (compactInclusion R) (coefficientAction τ.module)

theorem testGenerator_group (k : R.maximalCompact) (x : τ.module.Space) :
    τ.testGenerator (τ.module.groupAction k x) = τ.projectiveModule.groupAction k (τ.testGenerator x) := by
  change tensor τ.module 1 _ = groupAction τ.module k (tensor τ.module 1 x)
  rw [groupAction_tensor,map_one]

/-- Restrict a map from the test to the compact generators. -/
def testRestriction : τ.projectiveModule.arrows X →ₗ[ℂ] τ.intertwiners X where
  toFun f := (f.val.comp τ.testGenerator).intertwiningMap_of_isIntertwiningMap _ _ (by
    intro k x
    rw [LinearMap.comp_apply,τ.testGenerator_group,LinearMap.comp_apply]
    exact (arrows.intertwines f).1 k _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem testRestriction_apply (f : τ.projectiveModule.arrows X) (x : τ.module.Space) :
    τ.testRestriction X f x = f.val (τ.testGenerator x) := rfl

theorem testRestriction_unique (t : τ.intertwiners X) :
    ∃! f : τ.projectiveModule.arrows X, τ.testRestriction X f = t := by
  let Y : GKModule R :=
    { Space := X.Space, compactAction := X.groupAction,
      lieAction := X.lieAction, compatible := X.isGKModule }
  obtain ⟨f,hf,hu⟩ := compactEnvelopingInductionUniversal R τ.module Y t.toLinearMap
    t.isIntertwining (τ.intertwiner_lie X t)
  refine ⟨⟨f,hf.1,hf.2.1⟩,?_,?_⟩
  · ext x
    exact hf.2.2 x
  · intro g hg
    refine Subtype.ext (hu g.val ⟨(arrows.intertwines g).1,(arrows.intertwines g).2,?_⟩)
    intro x
    exact congrArg (fun a : τ.intertwiners X => a x) hg

/-- Evaluation on generators identifies arrows from the induced test with
compact-group intertwiners, even for targets in a different universe. -/
def testEquiv : τ.projectiveModule.arrows X ≃ₗ[ℂ] τ.intertwiners X :=
  LinearEquiv.ofBijective (τ.testRestriction X)
    ⟨fun f _ h => (τ.testRestriction_unique X (τ.testRestriction X f)).unique rfl h.symm,
      fun t => (τ.testRestriction_unique X t).exists⟩

theorem projectiveModule_projective : IsProjectiveTest.{v,u,max u z,w} τ.projectiveModule := by
  intro M N p hp f hr
  let t := τ.testRestriction N f
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  let : M.groupAction.IsSemisimpleRepresentation :=
    HasContinuousFiniteOrbits.isSemisimple ⟨M.isGKModule.1,M.isGKModule.2.1⟩
  obtain ⟨s,hs,he⟩ := Zuckerman.lift_of_semisimple τ.module.groupAction M.groupAction N.groupAction
    p hp.1 t.toLinearMap t.isIntertwining (fun x => hr (τ.testGenerator x))
  let r : τ.intertwiners M := s.intertwiningMap_of_isIntertwiningMap _ _ hs
  obtain ⟨g,hg,_⟩ := τ.testRestriction_unique M r
  refine ⟨g,?_⟩
  have h : τ.testRestriction N (hp.post _ g) = t := by
    ext x
    change p (τ.testRestriction M g x) = t x
    rw [hg]
    exact he x
  exact congrArg Subtype.val ((τ.testEquiv N).injective (show τ.testRestriction N (hp.post _ g) =
    τ.testRestriction N f from h))

end Langlands.RealReductive.VoganCompactType
