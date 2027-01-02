import Langlands.CategoryTheory.InductionMates
import Langlands.CategoryTheory.AdjunctionLift
import Langlands.Representation.Aubert.Connected.Parabolic
import Langlands.Representation.Aubert.General.RationalCuspidalNormalization
import Langlands.Representation.Aubert.General.RationalJacquetLength
import Langlands.Representation.Aubert.Twisted.RankFaceIso

/-! # The normalized rank face and the induction comparison for Aubert duality -/

noncomputable section
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000
universe u v
open CategoryTheory AlgebraicGeometry

namespace Langlands.Aubert.General.RationalPointFamily.Connected
open GroupScheme Group.RelativeWeylIndexing SmoothRep Twisted FaceStage InductionMates
open Langlands.CategoryTheory.AdjunctionLift
open Langlands.AlgebraicGeometry.PointTopology

private def liftFace {C M X Y : Type*} [Category* C] [Category* M] [Category* X] [Category* Y]
    (A : C ⥤ C) (S R : C ⥤ M) (L : M ⥤ Y) (hL : L.FullyFaithful)
    {U : C ⥤ X} {Q T : X ⥤ Y} {D : X ⥤ X} {E : Y ⥤ Y}
    (f : U ⋙ Q ⋙ E ≅ U ⋙ D ⋙ T) (c : E ≅ 𝟭 _)
    (hs : (A ⋙ S) ⋙ L = U ⋙ D ⋙ T) (hr : R ⋙ L = U ⋙ Q) :
    A ⋙ S ≅ R :=
  (hL.whiskeringRight C).preimageIso (eqToIso hs ≪≫ f.symm ≪≫
    Functor.isoWhiskerLeft (U ⋙ Q) c ≪≫ eqToIso hr.symm)

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) [LinearOrder (SimpleRoot i ν)]
  (t : ℕ) (K : Index i ν t)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν (Subtype.val K)
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν (Subtype.val K))
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi (Subtype.val K)
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν (Subtype.val K)
local notation "zK" => standardCocharacterForDuality i ν standardCocharacter hG hi hν (Subtype.val K)

/-- Use the signed face for the chosen longest representative and then the
terminal projection for the Levi, with its roots ordered as a subset. -/
def terminalJacquet :
    rationalRankAction.{u,v} hG i ν hi hν t ⋙ jacquet.{u,v} hG i ν hi hν t K ≅
      oppositeJacquet.{u,v} hG i ν hi hν t K := by
  let := hi.isSplitSubtorus.mono
  let := hG.smooth
  let := (hL).isAffineHom
  let := (hL).smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let : LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K.val)).X) :=
    rationalPoint_locallyCompactSpace k _
  let : NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K.val)).X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup _
  let e := faceLeviRootEquiv i ν hG hi hν K.val
  let : LinearOrder (SimpleRoot (iL) ν) := LinearOrder.lift' e e.injective
  let : Fintype (SimpleRoot (iL) ν) := Fintype.ofEquiv _ e.symm
  have ht : Fintype.card (SimpleRoot (iL) ν) = t := by
    rw [← Nat.card_eq_fintype_card, levi_card hG i ν hi hν t K]
  let := canonicalWeylFintype hG i hi ν hν
  let n := QuotientGroup.mk_surjective (longestRep (canonicalCoxeterSystem hG i hi ν hν) K.val)
  have hex := rationalAubertExact.{u,v}
  have hs := rationalAubertFace_length.{u,v} hG i ν hi hν K.val (zK).val (zK).property hex
    (fun K' _ _ _ _ ζ' hζ' => rationalAubertFace_exists.{u,v} hG i ν hi hν K' ζ' hζ')
  let f := rationalRankFaceIso.{u,v} hG i ν hi hν K.val n.choose n.choose_spec
    (zK).val (zK).property hex hs t (le_of_eq K.property.symm)
  let P := rationalFiniteRank.{u,v} hL (iL) ν hiL hνL t
  let c := rationalCuspidalTerminalIso.{u,v} hL (iL) ν hiL hνL t ht
  refine liftFace (rationalRankAction.{u,v} hG i ν hi hν t) (jacquet.{u,v} hG i ν hi hν t K)
    (oppositeJacquet.{u,v} hG i ν hi hν t K) P.ι P.fullyFaithfulι f c ?_ ?_
  · rfl
  · rfl

/-- The Jacquet map for the actual Aubert action, normalized on the Levi. -/
def actionJacquet :
    action.{u,v} hG i ν hi hν t ⋙ jacquet.{u,v} hG i ν hi hν t K ≅
      oppositeJacquet.{u,v} hG i ν hi hν t K ⋙ 𝟭 _ :=
  Functor.isoWhiskerRight (actionIso.{u,v} hG i ν hi hν t) (jacquet.{u,v} hG i ν hi hν t K) ≪≫
    terminalJacquet.{u,v} hG i ν hi hν t K

/-- The forward induction comparison is the inverse of the Frobenius mate. -/
def actionInduction :
    𝟭 _ ⋙ induction.{u,v} hG i ν hi hν t K ≅
      oppositeInduction.{u,v} hG i ν hi hν t K ⋙ action.{u,v} hG i ν hi hν t :=
  mates (frobenius.{u,v} hG i ν hi hν t K) (oppositeFrobenius.{u,v} hG i ν hi hν t K)
    (H := 𝟭 _) (Hb := action.{u,v} hG i ν hi hν t) (actionJacquet.{u,v} hG i ν hi hν t K)

/-- Compatibility with the Frobenius unit on each finite-length representation. -/
theorem actionInduction_unit :
    UnitCompat (frobenius.{u,v} hG i ν hi hν t K) (oppositeFrobenius.{u,v} hG i ν hi hν t K)
      (actionJacquet.{u,v} hG i ν hi hν t K) (actionInduction.{u,v} hG i ν hi hν t K) :=
  mates_unit (frobenius.{u,v} hG i ν hi hν t K) (oppositeFrobenius.{u,v} hG i ν hi hν t K)
    (H := 𝟭 _) (Hb := action.{u,v} hG i ν hi hν t) (actionJacquet.{u,v} hG i ν hi hν t K)

/-- Compatibility with the Frobenius counit on each Levi representation. -/
theorem actionInduction_counit :
    CounitCompat (frobenius.{u,v} hG i ν hi hν t K) (oppositeFrobenius.{u,v} hG i ν hi hν t K)
      (actionJacquet.{u,v} hG i ν hi hν t K) (actionInduction.{u,v} hG i ν hi hν t K) :=
  mates_counit (frobenius.{u,v} hG i ν hi hν t K) (oppositeFrobenius.{u,v} hG i ν hi hν t K)
    (H := 𝟭 _) (Hb := action.{u,v} hG i ν hi hν t) (actionJacquet.{u,v} hG i ν hi hν t K)

end Langlands.Aubert.General.RationalPointFamily.Connected
