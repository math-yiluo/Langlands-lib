import Langlands.Representation.Aubert.Connected.Rank
import Langlands.Representation.Aubert.Connected.FiniteParabolic
import Langlands.Representation.Aubert.General.RationalFaceRoots
import Mathlib.CategoryTheory.Pi.Basic

/-! # Parabolic functors at a fixed support size -/

noncomputable section
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
universe u v
open CategoryTheory AlgebraicGeometry

namespace Langlands.Aubert.General.RationalPointFamily.Connected
open GroupScheme SmoothRep Twisted FaceStage
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
variable [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (t : ℕ)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

/-- Keep all subsets of size `t`, including distinct associated subsets. -/
abbrev Index := {K : Finset (SimpleRoot i ν) // K.card = t}

/-- A choice of enumeration for finite sums on a rank stratum. -/
@[instance_reducible] def indexFintype (_hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (_hi : IsMaximalSplitTorus i) (t : ℕ) : Fintype (Index i ν t) := by
  haveI := finite_simpleRoot _hG _hi ν
  letI := Fintype.ofFinite (SimpleRoot i ν)
  infer_instance

variable (K : Index i ν t)

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν (Subtype.val K)
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν (Subtype.val K))
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi (Subtype.val K)
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν (Subtype.val K)
local notation "zK" => standardCocharacterForDuality i ν standardCocharacter hG hi hν (Subtype.val K)

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
/-- Rank `t` on the standard Levi in this coordinate is its full support rank. -/
theorem levi_card (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (t : ℕ) (K : Index i ν t) :
    haveI := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K.val).isAffineHom
    Nat.card (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K.val)) ν) = t := by
  let := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K.val).isAffineHom
  rw [Nat.card_congr (faceLeviRootEquiv i ν hG hi hν K.val), Nat.card_eq_fintype_card,
    Fintype.card_coe, K.property]

/-- The full-rank finite-length category of this standard Levi. -/
abbrev LeviRank :=
  haveI := (hL).isAffineHom
  Rank.{u,v} hL (iL) ν hiL hνL t

/-- Product of the Levi categories with separate coordinates for every subset. -/
abbrev LeviFamily := ∀ K : Index i ν t, LeviRank.{u,v} hG i ν hi hν t K

/-- Forget the support condition on the Levi side, retaining finite length. -/
abbrev leviInclusion : LeviRank.{u,v} hG i ν hi hν t K ⥤ Finite.Reps.{u,v} hL := by
  let := (hL).isAffineHom
  exact rationalRankInclusion.{u,v} hL (iL) ν hiL hνL t

local notation "bK" => leviRationalPointHomeomorph i ν (Subtype.val K)
local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν (Subtype.val K)
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν (Subtype.val K)
local notation "opp" => opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν (Subtype.val K)
  (Subtype.val zK) (Subtype.property zK)
local notation "closedN" => isClosed_oppositeUnipotent_localField i (Subtype.val zK)

private def restrictTo {C D : Type*} [Category* C] [Category* D]
    (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D)
    (h : ∀ X, P X → Q (F.obj X)) : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ F) fun X => h X.obj X.property

private theorem restrictTo_inclusion {H J : Type u} [Group H] [TopologicalSpace H]
    [Group J] [TopologicalSpace J] (P : ObjectProperty (SmoothRep.{0,u,v} ℂ H))
    (Q : ObjectProperty (SmoothRep.{0,u,v} ℂ J)) (F : SmoothRep.{0,u,v} ℂ H ⥤ SmoothRep.{0,u,v} ℂ J)
    (h : ∀ X, P X → Q (F.obj X)) (hp : P ≤ finiteLengthProperty H)
    (hq : Q ≤ finiteLengthProperty J) (hf : PreservesFiniteLength F) :
    restrictTo P Q F h ⋙ ObjectProperty.ιOfLE hq =
      ObjectProperty.ιOfLE hp ⋙ finiteLengthAction F hf := rfl

/-- Standard normalized induction at rank `t`. -/
def induction :
    LeviRank.{u,v} hG i ν hi hν t K ⥤ Rank.{u,v} hG i ν hi hν t := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  exact restrictTo (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t)
    (rationalFiniteRank.{u,v} hG i ν hi hν t)
    (coarseInduction.{u,max (u+1) v} (std) (closedU) bK)
    (rationalStandardInduction_finiteRank.{u,v} hG i ν hi hν K.val t)

theorem induction_inclusion :
    induction.{u,v} hG i ν hi hν t K ⋙ rationalRankInclusion.{u,v} hG i ν hi hν t =
      leviInclusion.{u,v} hG i ν hi hν t K ⋙ Finite.induction.{u,v} hG i ν hi hν K.val := by
  let := (hL).isAffineHom
  unfold induction Finite.induction leviInclusion rationalRankInclusion
  exact restrictTo_inclusion _ _ _ _ _ _ _

/-- Opposite normalized induction at rank `t`. -/
def oppositeInduction :
    LeviRank.{u,v} hG i ν hi hν t K ⥤ Rank.{u,v} hG i ν hi hν t := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  exact restrictTo (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t)
    (rationalFiniteRank.{u,v} hG i ν hi hν t)
    (coarseInduction.{u,max (u+1) v} (opp) (closedN) bK)
    (rationalOppositeInduction_finiteRank.{u,v} hG i ν hi hν K.val (zK).val (zK).property t)

theorem oppositeInduction_inclusion :
    oppositeInduction.{u,v} hG i ν hi hν t K ⋙ rationalRankInclusion.{u,v} hG i ν hi hν t =
      leviInclusion.{u,v} hG i ν hi hν t K ⋙ Finite.oppositeInduction.{u,v} hG i ν hi hν K.val := by
  let := (hL).isAffineHom
  unfold oppositeInduction Finite.oppositeInduction leviInclusion rationalRankInclusion
  exact restrictTo_inclusion _ _ _ _ _ _ _

/-- Standard normalized Jacquet restriction at rank `t`. -/
def jacquet :
    Rank.{u,v} hG i ν hi hν t ⥤ LeviRank.{u,v} hG i ν hi hν t K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  exact (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t).lift
    (rationalRankInclusion.{u,v} hG i ν hi hν t ⋙ Finite.jacquet.{u,v} hG i ν hi hν K.val ⋙ (finiteLengthProperty _).ι) fun X =>
      rationalStandardJacquet_rank.{u,v} hG i ν hi hν K.val t X.obj X.property.2 X.property.1

theorem jacquet_inclusion :
    jacquet.{u,v} hG i ν hi hν t K ⋙ leviInclusion.{u,v} hG i ν hi hν t K =
      rationalRankInclusion.{u,v} hG i ν hi hν t ⋙ Finite.jacquet.{u,v} hG i ν hi hν K.val := rfl

/-- Opposite normalized Jacquet restriction at rank `t`. -/
def oppositeJacquet :
    Rank.{u,v} hG i ν hi hν t ⥤ LeviRank.{u,v} hG i ν hi hν t K := by
  let := (hL).isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  exact (rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t).lift
    (rationalRankInclusion.{u,v} hG i ν hi hν t ⋙ Finite.oppositeJacquet.{u,v} hG i ν hi hν K.val ⋙ (finiteLengthProperty _).ι) fun X =>
      rationalOppositeJacquet_rank.{u,v} hG i ν hi hν K.val (zK).val (zK).property t X.obj X.property.2 X.property.1

theorem oppositeJacquet_inclusion :
    oppositeJacquet.{u,v} hG i ν hi hν t K ⋙ leviInclusion.{u,v} hG i ν hi hν t K =
      rationalRankInclusion.{u,v} hG i ν hi hν t ⋙ Finite.oppositeJacquet.{u,v} hG i ν hi hν K.val := rfl

/-- Standard first adjunction restricted to rank `t`. -/
def frobenius :
    jacquet.{u,v} hG i ν hi hν t K ⊣ induction.{u,v} hG i ν hi hν t K :=
  (Finite.frobenius.{u,v} hG i ν hi hν K.val).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (rationalRankInclusion.{u,v} hG i ν hi hν t))
    (Functor.FullyFaithful.ofFullyFaithful (leviInclusion.{u,v} hG i ν hi hν t K))
    (eqToIso (jacquet_inclusion.{u,v} hG i ν hi hν t K).symm)
    (eqToIso (induction_inclusion.{u,v} hG i ν hi hν t K).symm)

/-- Opposite first adjunction restricted to rank `t`. -/
def oppositeFrobenius :
    oppositeJacquet.{u,v} hG i ν hi hν t K ⊣ oppositeInduction.{u,v} hG i ν hi hν t K :=
  (Finite.oppositeFrobenius.{u,v} hG i ν hi hν K.val).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (rationalRankInclusion.{u,v} hG i ν hi hν t))
    (Functor.FullyFaithful.ofFullyFaithful (leviInclusion.{u,v} hG i ν hi hν t K))
    (eqToIso (oppositeJacquet_inclusion.{u,v} hG i ν hi hν t K).symm)
    (eqToIso (oppositeInduction_inclusion.{u,v} hG i ν hi hν t K).symm)

/-- Restrict a given second adjunction for standard induction to rank `t`. -/
def secondOf
    (adj : Finite.induction.{u,v} hG i ν hi hν K.val ⊣ Finite.oppositeJacquet.{u,v} hG i ν hi hν K.val) :
    induction.{u,v} hG i ν hi hν t K ⊣ oppositeJacquet.{u,v} hG i ν hi hν t K :=
  adj.restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (leviInclusion.{u,v} hG i ν hi hν t K))
    (Functor.FullyFaithful.ofFullyFaithful (rationalRankInclusion.{u,v} hG i ν hi hν t))
    (eqToIso (induction_inclusion.{u,v} hG i ν hi hν t K).symm)
    (eqToIso (oppositeJacquet_inclusion.{u,v} hG i ν hi hν t K).symm)

/-- Restrict a given second adjunction for opposite induction to rank `t`. -/
def oppositeSecondOf
    (adj : Finite.oppositeInduction.{u,v} hG i ν hi hν K.val ⊣ Finite.jacquet.{u,v} hG i ν hi hν K.val) :
    oppositeInduction.{u,v} hG i ν hi hν t K ⊣ jacquet.{u,v} hG i ν hi hν t K :=
  adj.restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (leviInclusion.{u,v} hG i ν hi hν t K))
    (Functor.FullyFaithful.ofFullyFaithful (rationalRankInclusion.{u,v} hG i ν hi hν t))
    (eqToIso (oppositeInduction_inclusion.{u,v} hG i ν hi hν t K).symm)
    (eqToIso (jacquet_inclusion.{u,v} hG i ν hi hν t K).symm)

end Langlands.Aubert.General.RationalPointFamily.Connected
