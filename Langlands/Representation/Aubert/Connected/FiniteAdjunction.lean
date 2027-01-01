import Langlands.Representation.Aubert.Connected.FiniteParabolic
import Langlands.Representation.Aubert.Connected.InductionDual
import Langlands.Representation.Aubert.General.RationalFiniteLengthContragredient
import Langlands.Representation.Aubert.General.RationalJacquetDualityProof
import Mathlib.CategoryTheory.Adjunction.Opposites

/-! # Second adjunctions via finite-length duality -/

noncomputable section
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
universe u v
open CategoryTheory AlgebraicGeometry

namespace Langlands.Aubert.General.RationalPointFamily.Connected.Finite
open GroupScheme SmoothRep Twisted FaceStage
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The finite-length duality in the carrier universe of the rank categories. -/
abbrev dual (hG : IsConnectedReductive G) : Reps.{u,v} hG ≌ (Reps.{u,v} hG)ᵒᵖ :=
  rationalFiniteLengthContragredientEquivalence.{u,max (u+1) v} hG

section
variable {H J : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J]

private def restrictDualIso (F : SmoothRep.{0,u,v} ℂ H ⥤ SmoothRep.{0,u,v} ℂ J)
    (hf : PreservesFiniteLength F) (h : ContragredientPreservesFiniteLength.{u,v} H)
    (j : ContragredientPreservesFiniteLength.{u,v} J)
    (e : F.op ⋙ contragredientFunctor ≅ contragredientFunctor ⋙ F) :
    (finiteLengthAction F hf).op ⋙ finiteLengthContragredient j ≅
      finiteLengthContragredient h ⋙ finiteLengthAction F hf :=
  ((finiteLengthProperty J).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (finiteLengthProperty H).ι.op e)

private def chartDualIso {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (F R : SmoothRep.{0,u,v} ℂ H ⥤ SmoothRep.{0,u,v} ℂ M) (b : J ≃ₜ* M)
    (hf : PreservesFiniteLength (F ⋙ pullbackFunctor b))
    (hr : PreservesFiniteLength (R ⋙ pullbackFunctor b))
    (h : ContragredientPreservesFiniteLength.{u,v} H)
    (j : ContragredientPreservesFiniteLength.{u,v} J)
    (e : (finiteLengthProperty H).ι.op ⋙ contragredientFunctor ⋙ F ≅
      (finiteLengthProperty H).ι.op ⋙ R.op ⋙ contragredientFunctor) :
    finiteLengthContragredient h ⋙ finiteLengthAction (F ⋙ pullbackFunctor b) hf ≅
      (finiteLengthAction (R ⋙ pullbackFunctor b) hr).op ⋙ finiteLengthContragredient j :=
  ((finiteLengthProperty J).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerRight e (pullbackFunctor b) ≪≫
      Functor.isoWhiskerLeft ((finiteLengthProperty H).ι.op ⋙ R.op)
        (contragredientPullbackNatIso b).symm)
end

section
variable {C M : Type*} [Category* C] [Category* M] (d : C ≌ Cᵒᵖ) (e : M ≌ Mᵒᵖ)

/-- Reverse a comparison across the two dualities. -/
def reverseComparison {F R : C ⥤ M} (a : d.inverse ⋙ F ≅ R.op ⋙ e.inverse) :
    d.functor ⋙ R.op ≅ F ⋙ e.functor :=
  (Iso.compInverseIso (H := e.symm) (F := F) (G := d.functor ⋙ R.op)
    (Functor.isoWhiskerRight d.unitIso F ≪≫ Functor.isoWhiskerLeft d.functor a)).symm

/-- Transport a first adjunction along the inverse duality functors and undo `op`. -/
def dualAdjunction {I : M ⥤ C} {S R : C ⥤ M} (p : S ⊣ I)
    (a : I.op ⋙ d.inverse ≅ e.inverse ⋙ I) (b : d.inverse ⋙ S ≅ R.op ⋙ e.inverse) :
    I ⊣ R :=
  (p.restrictFullyFaithful (L := R.op) (R := I.op) d.fullyFaithfulInverse
    e.fullyFaithfulInverse b a.symm).unop

/-- Use the forward duality functors to transport the opposite first adjunction. -/
def oppositeDualAdjunction {I : M ⥤ C} {S R : C ⥤ M} (p : R ⊣ I)
    (a : I.op ⋙ d.inverse ≅ e.inverse ⋙ I) (b : d.inverse ⋙ S ≅ R.op ⋙ e.inverse) :
    I ⊣ S :=
  p.op.restrictFullyFaithful e.fullyFaithfulFunctor d.fullyFaithfulFunctor
    (reverseComparison e d a.symm) (reverseComparison d e b)
end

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

/-- Integral duality of normalized standard induction on finite-length objects. -/
def inductionDual :
    (induction.{u,v} hG i ν hi hν K).op ⋙ rationalFiniteLengthContragredient.{u,max (u+1) v} hG ≅
      rationalFiniteLengthContragredient.{u,max (u+1) v} hL ⋙ induction.{u,v} hG i ν hi hν K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let := (hL).smooth
  let : IsTopologicalGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    rationalPoint_isTopologicalGroup k _
  dsimp only [induction, rationalFiniteLengthContragredient]
  exact restrictDualIso.{u,max (u+1) v} (coarseInduction.{u,max (u+1) v} (std) (closedU) bK) _
    (rationalPointsContragredientFiniteLength.{u,max (u+1) v} k _ hL)
    (rationalPointsContragredientFiniteLength.{u,max (u+1) v} k _ hG)
    (Connected.standardInductionDual.{u,v} hG i ν hi hν K)

/-- Integral duality of normalized opposite induction on finite-length objects. -/
def oppositeInductionDual :
    (oppositeInduction.{u,v} hG i ν hi hν K).op ⋙ rationalFiniteLengthContragredient.{u,max (u+1) v} hG ≅
      rationalFiniteLengthContragredient.{u,max (u+1) v} hL ⋙ oppositeInduction.{u,v} hG i ν hi hν K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let := (hL).smooth
  let : IsTopologicalGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    rationalPoint_isTopologicalGroup k _
  dsimp only [oppositeInduction, rationalFiniteLengthContragredient]
  exact restrictDualIso.{u,max (u+1) v} (coarseInduction.{u,max (u+1) v} (opp) (closedN) bK) _
    (rationalPointsContragredientFiniteLength.{u,max (u+1) v} k _ hL)
    (rationalPointsContragredientFiniteLength.{u,max (u+1) v} k _ hG)
    (Connected.oppositeInductionDual.{u,v} hG i ν hi hν K (zK).val (zK).property)

/-- Standard Jacquet restriction of the dual is dual to opposite restriction. -/
def jacquetDual :
    rationalFiniteLengthContragredient.{u,max (u+1) v} hG ⋙ jacquet.{u,v} hG i ν hi hν K ≅
      (oppositeJacquet.{u,v} hG i ν hi hν K).op ⋙ rationalFiniteLengthContragredient.{u,max (u+1) v} hL := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let := (hL).smooth
  let : IsTopologicalGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    rationalPoint_isTopologicalGroup k _
  dsimp only [jacquet, oppositeJacquet, coarseJacquet, rationalFiniteLengthContragredient]
  refine chartDualIso.{u,max (u+1) v} (jacquetFunctor.{u,max (u+1) v} (std) (closedU))
    (jacquetFunctor.{u,max (u+1) v} (opp) (closedN)) bK _ _
    (rationalPointsContragredientFiniteLength.{u,max (u+1) v} k _ hG)
    (rationalPointsContragredientFiniteLength.{u,max (u+1) v} k _ hL) ?_
  exact NatIso.ofComponents (fun A =>
    finiteLengthJacquetDualityIso.{u,v} i ν standardCocharacter hG hi hν
      rationalNaturalJacquetDuality rationalPointsFiniteLengthAdmissible K (closedU)
      (zK).val (zK).property A.unop.obj A.unop.property) fun {A B} f =>
    finiteLengthJacquetDualityIso_naturality.{u,v} i ν standardCocharacter hG hi hν
      rationalNaturalJacquetDuality rationalPointsFiniteLengthAdmissible K (closedU)
      (zK).val (zK).property _ _ B.unop.property A.unop.property f.unop.hom

/-- Normalized standard induction is left adjoint to opposite Jacquet restriction. -/
def second :
    induction.{u,v} hG i ν hi hν K ⊣ oppositeJacquet.{u,v} hG i ν hi hν K :=
  dualAdjunction (dual.{u,v} hG) (dual.{u,v} hL) (frobenius.{u,v} hG i ν hi hν K)
    (inductionDual.{u,v} hG i ν hi hν K) (jacquetDual.{u,v} hG i ν hi hν K)

/-- Normalized opposite induction is left adjoint to standard Jacquet restriction. -/
def oppositeSecond :
    oppositeInduction.{u,v} hG i ν hi hν K ⊣ jacquet.{u,v} hG i ν hi hν K :=
  oppositeDualAdjunction (dual.{u,v} hG) (dual.{u,v} hL)
    (oppositeFrobenius.{u,v} hG i ν hi hν K)
    (oppositeInductionDual.{u,v} hG i ν hi hν K) (jacquetDual.{u,v} hG i ν hi hν K)

end Langlands.Aubert.General.RationalPointFamily.Connected.Finite
