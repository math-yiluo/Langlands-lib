import Langlands.Endoscopy.GenericIntertwining.WallRadicals
import Langlands.Endoscopy.GenericIntertwining.InnerHaar
import Langlands.Endoscopy.GenericIntertwining.RationalRefinement

/-! # Normalized induction through the Levi of a signed wall -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct
open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe u v

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G} {m : ℕ}

/-- One step, written in the frame where the Levi of the two inducing
parabolics is fixed. The original and transported weight lists may differ. -/
structure WallData (i : S.toGrp ⟶ G) (m : ℕ) where
  model : CompactModel i
  s : cocharacterLattice S
  t : cocharacterLattice S
  e : cocharacterLattice S
  d₀ : BlockWeights m
  d₁ : BlockWeights m
  d₂ : BlockWeights m
  before : SignedPermutation m
  after : SignedPermutation m
  label : Root m
  move : MaximalMove before after label
  pairings : BlockPairings i s t e d₀ d₁ d₂ before after

namespace WallData

variable (Z : WallData i m)

/-- Cocharacter cutting out the larger parabolic of this step. -/
abbrev boundary := wall Z.t Z.e Z.d₁ Z.d₂ Z.before Z.after Z.label

abbrev larger := CommGroupScheme.groupHom Z.boundary ≫ i
abbrev source := CommGroupScheme.groupHom Z.t ≫ i
abbrev target := CommGroupScheme.groupHom Z.e ≫ i

abbrev left : Refinement (outer Z.model.level.reductive Z.larger) :=
  stages Z.model.level.reductive
    (Z.pairings.nested_wall Z.move Z.model.level.reductive Z.model.level.torus).1

abbrev right : Refinement (outer Z.model.level.reductive Z.larger) :=
  stages Z.model.level.reductive
    (Z.pairings.nested_wall Z.move Z.model.level.reductive Z.model.level.torus).2

/-- Both flat-section arguments use the same subgroup inside the wall Levi. -/
theorem models :
    Z.left.InnerModel Z.model.K.toSubgroup (Z.model.K.toSubgroup.subgroupOf (levi Z.larger)) ∧
    Z.right.InnerModel Z.model.K.toSubgroup (Z.model.K.toSubgroup.subgroupOf (levi Z.larger)) := by
  have hp := Z.pairings.nested_wall Z.move Z.model.level.reductive Z.model.level.torus
  exact ⟨Z.model.innerModel hp.1 ⟨_, rfl⟩, Z.model.innerModel hp.2 ⟨_, rfl⟩⟩

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [LocallyOfFiniteType G.X.hom] in
private theorem sameLevi : Dynamic.centralizer (moved Z.source 1) = Dynamic.centralizer Z.target := by
  simp only [moved, innerIso_one_hom, Category.comp_id]
  exact (Z.pairings.centralizers Z.model.level).2.symm

/-- In the common frame the comparison uses the identity representative. -/
def change : Lift Z.left.ambientParabolic Z.right.ambientParabolic :=
  lift Z.source Z.target 1 Z.sameLevi

/-- Integration subgroup of the target radical in the common frame. -/
abbrev subgroup := (oppositeRadical Z.source).subgroupOf (radical Z.target)

/-- The inner integral runs over the full target radical in the wall Levi. -/
def full : Z.left.FullRadical Z.right 1 Z.subgroup where
  complement := by
    let : Smooth G.X.hom := Z.model.level.reductive.smooth
    let w := lift Z.source Z.target 1 Z.sameLevi
    have hc := closedComplement w Z.sameLevi
    have he : complement w = Z.subgroup := by
      change (oppositeRadical (moved Z.source 1)).subgroupOf (radical Z.target) = _
      simp only [moved, innerIso_one_hom, Category.comp_id]
    rw [he] at hc
    exact hc
  inner := Z.pairings.innerCoordinates Z.move Z.model.level.reductive Z.model.level.torus
  point _ := rfl

end WallData
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
