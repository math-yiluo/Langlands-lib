import Langlands.Representation.Aubert.Twisted.RankMateIso
import Langlands.Representation.Aubert.General.RationalFiniteLengthDuality
import Mathlib.CategoryTheory.Adjunction.Restrict

/-! # Parabolic functors and first adjunctions in rational Levi coordinates -/

noncomputable section
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
universe u v
open CategoryTheory AlgebraicGeometry

namespace Langlands.Aubert.General.RationalPointFamily.Connected.Finite
open GroupScheme SmoothRep Twisted FaceStage
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Finite-length smooth complex representations of the rational points. -/
abbrev Reps (hG : IsConnectedReductive G) :=
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  (finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).FullSubcategory

variable [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (K : Finset (SimpleRoot i ν))

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "bK" => leviRationalPointHomeomorph i ν K
local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν K
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν K
local notation "zK" => standardCocharacterForDuality i ν standardCocharacter hG hi hν K
local notation "opp" => opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K
  (Subtype.val zK) (Subtype.property zK)
local notation "closedN" => isClosed_oppositeUnipotent_localField i (Subtype.val zK)

/-- Standard normalized induction in the Levi chart. -/
def induction : Reps.{u,v} hL ⥤ Reps.{u,v} hG := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  exact finiteLengthAction (coarseInduction.{u,max (u+1) v} (std) (closedU) bK) fun X hX =>
    canonicalStandardInduction_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K _
      (pullbackFunctor_preservesFiniteLength (bK).symm X hX)

/-- Opposite normalized induction in the Levi chart. -/
def oppositeInduction : Reps.{u,v} hL ⥤ Reps.{u,v} hG := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  exact finiteLengthAction (coarseInduction.{u,max (u+1) v} (opp) (closedN) bK) fun X hX =>
    canonicalOppositeInduction_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K (zK).val (zK).property _
      (pullbackFunctor_preservesFiniteLength (bK).symm X hX)

/-- Standard normalized jacquet in the Levi chart. -/
def jacquet : Reps.{u,v} hG ⥤ Reps.{u,v} hL := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  exact finiteLengthAction (coarseJacquet.{u,max (u+1) v} (std) (closedU) bK) fun X hX =>
    pullbackFunctor_preservesFiniteLength bK _
      (canonicalStandardJacquet_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K X hX)

/-- Opposite normalized jacquet in the Levi chart. -/
def oppositeJacquet : Reps.{u,v} hG ⥤ Reps.{u,v} hL := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  exact finiteLengthAction (coarseJacquet.{u,max (u+1) v} (opp) (closedN) bK) fun X hX =>
    pullbackFunctor_preservesFiniteLength bK _
      (canonicalOppositeJacquet_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K (zK).val (zK).property X hX)

/-- Standard Frobenius adjunction in the Levi chart. -/
def frobenius :
    jacquet.{u,v} hG i ν hi hν K ⊣ induction.{u,v} hG i ν hi hν K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  exact (coarseAdjunction.{u,max (u+1) v} (std) (closedU) bK
    (standardUnipotent_isUnimodular_of_standardCocharacterStatement
      i ν standardCocharacter hG hi hν K (closedU))).restrictFullyFaithful
      (finiteLengthProperty _).fullyFaithfulι (finiteLengthProperty _).fullyFaithfulι
      (Iso.refl _) (Iso.refl _)

/-- Opposite Frobenius adjunction in the Levi chart. -/
def oppositeFrobenius :
    oppositeJacquet.{u,v} hG i ν hi hν K ⊣ oppositeInduction.{u,v} hG i ν hi hν K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  exact (coarseAdjunction.{u,max (u+1) v} (opp) (closedN) bK
    (DynamicNormalization.dynamicUnipotent_isUnimodular k G hG _ (closedN) :
      IsUnimodularModulus (oppositeUnipotent i (zK).val) (closedN))).restrictFullyFaithful
      (finiteLengthProperty _).fullyFaithfulι (finiteLengthProperty _).fullyFaithfulι
      (Iso.refl _) (Iso.refl _)

end Langlands.Aubert.General.RationalPointFamily.Connected.Finite
