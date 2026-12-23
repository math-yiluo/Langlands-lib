import Langlands.Representation.Aubert.General.RationalRankFace
import Langlands.Representation.Aubert.Twisted.FaceCell

/-! # Component action on the rational comparison at fixed cuspidal rank -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open CategoryTheory
universe u v uI uG uV

namespace Langlands.Aubert.Twisted
open General General.FaceStage CutComplex Jacquet.Localization

variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]

namespace FaceAction

variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]
  {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G}
  {E : Comparison C D} (H : FaceAction E)
  {X Y : SmoothRep.{0,uG,max uI uG uV} ℂ G} (T : Transport H.outer.θ X Y)

variable [∀ s, CompactSpace (Induction.LeftQuotient (C.P s))]
  [∀ s, CompactSpace (Induction.LeftQuotient (D.P s))]
  [T2Space G] (hQ : IsClosed (E.Q : Set G))
  {P U : Subgroup G} (d : IsSemidirectDecomposition P E.M U) (hu : IsClosed (U : Set G))
  (R : LeviCompatibility P U E.b H.outer.θ H.inner.θ)

open MeasureTheory
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

variable (ν : Measure U) [ν.IsHaarMeasure] [ν.Regular]
  (hd : ∀ g : G, g ∈ E.Q → g ∈ U → g = 1)
  (hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
    IsCompact (K : Set G) ∧ IsOppositeCellLevel E.Q U K ∧ K ≤ W)
  (hmod : ∀ m : E.M,
    ((HaarModulus.closedInverseHalfCharacter U hu E.M d.levi_le_normalizer m : ℂˣ) : ℂ) *
    ((HaarModulus.closedHalfCharacter E.N E.closed E.Q E.dec.le_normalizer
      ⟨m, E.dec.levi_le m.property⟩ : ℂˣ) : ℂ) *
    ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hu E.M
      d.levi_le_normalizer) m : ℂˣ) : ℂ) = 1)

/-- Prescribing the ambient degree by an equality leaves the orientation unchanged. -/
theorem oppositeCellMapDegree_apply (hθ : Function.Involutive H.outer.θ)
    (k l : ℕ) (hl : Fintype.card κ - Fintype.card ι + k = l)
    (v : (terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj X)) :
    (R.restrict d hu (Transport.onTerminal.{uI,uG,uV} D H.outer T l)).lin
      (SmoothRep.hom ((E.cellMapDegree.{uI,uG,uV} d hu
        (oppositeCellUnit.{uG,max uI uV} E.dec E.closed hu d.levi_le_normalizer
          ν E.projection hd hcof hmod) hQ k l hl).app X) v) =
    orientationSign H.outer.a (exteriorRoots E.e) •
      SmoothRep.hom ((E.cellMapDegree.{uI,uG,uV} d hu
        (oppositeCellUnit.{uG,max uI uV} E.dec E.closed hu d.levi_le_normalizer
          ν E.projection hd hcof hmod) hQ k l hl).app Y) ((H.innerTerminal.{uI,uG,uV} T k).lin v) := by
  subst l
  exact H.oppositeCellMap_apply.{uI,uG,uV} T hQ d hu R ν hd hcof hmod hθ k v

end FaceAction
end Langlands.Aubert.Twisted

open AlgebraicGeometry Finset MeasureTheory
namespace Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj
open GroupScheme Group.RelativeWeylIndexing FaceStage StandardComplex CorrectedFiltration JacquetComplex CutComplex
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [LinearOrder (SimpleRoot i ν)]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

open Twisted

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
  [Mono i.hom.hom.left]

local notation "roots" => relativeRootSystem k G hG T i hi

/-- Compatible automorphisms of the rational family indexed by removed roots. -/
abbrev rationalFamilyTwist :=
  letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let C := rationalFaceFamily hG i ν hi hν
  FamilyTwist C.P C.M C.U

/-- Signed component transport on the terminal quotient of given cuspidal rank. -/
def rationalRankTransport (F : rationalFamilyTwist hG i ν hi hν)
    {A B : aubertReps.{u,v} hG} (S : Transport F.θ A B) (t : ℕ) :
    Transport F.θ ((rationalAubertRankFunctor.{u,v} hG i ν hi hν t).obj A)
      ((rationalAubertRankFunctor.{u,v} hG i ν hi hν t).obj B) := by
  letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  exact Transport.onTerminal.{u,u,max (u+1) v} (rationalFaceFamily hG i ν hi hν) F S
    (Fintype.card (SimpleRoot i ν) - t)

variable [Fintype (Weyl i)] (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
  [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K

variable [T2Space (RationalPoint k G.X)]
variable [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "rootsL" => relativeRootSystem k _ hL T (iL) hiL
local notation "bK" => leviRationalPointHomeomorph i ν K
attribute [local instance] compactAmbient compactInner
local notation "cmp" => rationalFaceComparison hG i ν hi hν K n hn ζ hζ
local notation "closedQ" => rationalFaceComparison_closed hG i ν hi hν K n hn ζ hζ

/-- Compatible component actions on the face attached to a standard Levi. -/
abbrev rationalFaceAction :=
  letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  letI := (hiL).isSplitSubtorus.mono
  letI := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  FaceAction (cmp)

variable (H : rationalFaceAction hG i ν hi hν K n hn ζ hζ)

/-- The orientation of the ambient simple roots outside the conjugated face. -/
def rationalExteriorSign : ℂ :=
  letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  letI := (hiL).isSplitSubtorus.mono
  letI := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  orientationSign H.outer.a (exteriorRoots (cmp).e)

local notation "rQ" => coarseJacquet
  (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
  (isClosed_oppositeUnipotent_localField i ζ) bK
local notation "restrictQ" => H.levi.restrict
  (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
  (isClosed_oppositeUnipotent_localField i ζ)

/-- Conjugating the rational rank comparison contributes the exterior sign. -/
theorem rationalRankFaceMap_component :
  letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  letI := (hiL).isSplitSubtorus.mono
  letI := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  ∀ (R : LeviCompatibility (parabolic i ν K) (unipotent i ν K) bK H.outer.θ H.inner.θ)
    (_hθ : Function.Involutive H.outer.θ) {A B : aubertReps.{u,v} hG}
    (S : Transport H.outer.θ A B) (t : ℕ) (ht : t ≤ K.card)
    (x : (rationalAubertRankFunctor.{u,v} hL (iL) ν hiL hνL t).obj ((rQ).obj A)),
    (R.restrict (std K) (closedU K) (rationalRankTransport.{u,v} hG i ν hi hν H.outer S t)).lin
      (SmoothRep.hom ((rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ t ht).app A) x) =
    rationalExteriorSign hG i ν hi hν K n hn ζ hζ H •
      SmoothRep.hom ((rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ t ht).app B)
        ((rationalRankTransport.{u,v} hL (iL) ν hiL hνL H.inner (restrictQ S) t).lin x) := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := (hiL).isSplitSubtorus.mono
  let := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  intro R hθ A B S t ht x
  have hl : Fintype.card (SimpleRoot i ν) - Fintype.card (SimpleRoot (iL) ν) +
      (Fintype.card (SimpleRoot (iL) ν) - t) = Fintype.card (SimpleRoot i ν) - t := by
    have hc := congrArg Finset.card (associatedFace_image hG i ν hi hν K)
    rw [card_map, card_univ, card_associatedSubset] at hc
    have := K.card_le_univ
    omega
  let : MeasurableSpace (unipotent i ν K) := borel _
  have : BorelSpace (unipotent i ν K) := ⟨rfl⟩
  have : LocallyCompactSpace (unipotent i ν K) := (closedU K).locallyCompactSpace
  have hm := rationalOppositeCell_hypotheses hG i ν hi hν K ζ hζ
  exact FaceAction.oppositeCellMapDegree_apply.{u,u,max (u+1) v} (E := cmp) (X := A) (Y := B) H S
    (closedQ) (std K) (closedU K) R Measure.haar hm.2.1 hm.2.2.1 hm.2.2.2.1 hθ
    (Fintype.card (SimpleRoot (iL) ν) - t) (Fintype.card (SimpleRoot i ν) - t) hl x

end Langlands.Aubert.General.RationalPointFamily
