import Langlands.Representation.Aubert.General.RationalAubertFace
import Langlands.Representation.Aubert.General.FiniteLengthComparison
import Langlands.Representation.Aubert.General.RationalAubertExactStatement

/-! # Length and invertibility of the rational Aubert face comparison -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
universe u v
open CategoryTheory AlgebraicGeometry Finset

namespace Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj
open GroupScheme Group.RelativeWeylIndexing FaceStage StandardComplex CorrectedFiltration JacquetComplex CutComplex
open Langlands.AlgebraicGeometry.PointTopology
open SmoothRep

/-- Exactness and preservation of irreducibles imply length preservation. -/
theorem rationalAubertFunctor_length {k : Type u} [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (hi : IsMaximalSplitTorus i) (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    [LinearOrder (aubertRoots hG i ν)] (hex : RationalAubertExactStatement.{u,v})
    (X : aubertReps.{u,v} hG) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    X.HasFiniteLength →
      repLength ((rationalAubertFunctor.{u,v} hG i ν hi hν).obj X).representation =
        repLength X.representation := by
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  intro hx
  have he := hex k G hG T i ν hi hν
  refine imageLength_eq_of_irreducibles (F := rationalAubertFunctor.{u,v} hG i ν hi hν)
    (D := 𝟭 _) he.2.2.2.2.1 preservesFiniteLengthShortExact_id ?_ X hx
  intro Y hY
  exact (repLength_eq_one_iff.mpr (he.2.2.2.2.2.1 Y hY)).trans
    (repLength_eq_one_iff.mpr hY).symm

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [LinearOrder (SimpleRoot i ν)]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

variable [Mono i.hom.hom.left] [Fintype (Weyl i)] (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
  [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)] [T2Space (RationalPoint k G.X)]

variable [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "roots" => relativeRootSystem k G hG T i hi
local notation "bK" => leviRationalPointHomeomorph i ν K
local notation "rP" => coarseJacquet (std K) (closedU K) bK
local notation "rQ" => coarseJacquet
  (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
  (isClosed_oppositeUnipotent_localField i ζ) bK
local notation "DG" => rationalAubertFunctor hG i ν hi hν
local notation "DL" => rationalAubertFunctor hL (iL) ν hiL hνL

/-- The Aubert functor after opposite Jacquet restriction, on Levi scheme points. -/
abbrev aubertFaceSource : aubertReps.{u,v} hG ⥤ aubertReps.{u,v} hL := (rQ) ⋙ (DL)

/-- Standard Jacquet restriction of the Aubert functor, on Levi scheme points. -/
abbrev aubertFaceTarget : aubertReps.{u,v} hG ⥤ aubertReps.{u,v} hL := (DG) ⋙ (rP)

omit [Mono i.hom.hom.left] [Fintype (Weyl i)] in
/-- The supportwise comparison supplies a surjection at every irreducible object. -/
theorem rationalAubertFace_exists (X : aubertReps.{u,v} hG) (hx : X.IsIrreducible) :
    ∃ f : (aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ).obj X ⟶
      (aubertFaceTarget.{u,v} hG i ν hi hν K).obj X, Function.Surjective (hom f) := by
  obtain ⟨I, hI⟩ := rationalAubertSeries_exists.{u,v} hG i ν hi hν X hx
  have hX := rationalAubertSeries_support.{u,v} hG i ν hi hν I hI
  have hf := hasFiniteLength_of_isIrreducible hx
  let := hi.isSplitSubtorus.mono
  let := canonicalWeylFintype hG i hi ν hν
  obtain ⟨m, hm⟩ := QuotientGroup.mk_surjective
    (longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  exact ⟨rationalAubertFaceApp.{u,v} hG i ν hi hν K m hm ζ hζ I X hX hf,
    rationalAubertFaceApp_surjective.{u,v} hG i ν hi hν K m hm ζ hζ I X hX hf⟩

omit [Mono i.hom.hom.left] [Fintype (Weyl i)] [T2Space (RationalPoint k G.X)]
    [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
    [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
    [LinearOrder (SimpleRoot i ν)] in
/-- Exactness on the opposite restriction side. -/
theorem aubertFaceSource_exact (hex : RationalAubertExactStatement.{u,v}) :
    PreservesFiniteLengthShortExact (aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ) := by
  have hQ := canonicalOppositeJacquet_preservesFiniteLength.{u,max (u+1) v}
    hG i ν hi hν K ζ hζ
  have hpb := pullbackFunctor_preservesFiniteLength.{u,u,max (u+1) v} bK
  have he := hex k _ hL T (iL) ν hiL hνL
  refine PreservesFiniteLengthShortExact.comp (hQ.comp hpb) ?_ he.2.2.2.2.1
  refine PreservesFiniteLengthShortExact.comp hQ ?_ (pullbackFunctor_preservesShortExact bK)
  apply jacquetFunctor_preservesShortExact
  exact BruhatTits.dynamicUnipotent_isLimitOfCompactSubgroups
    BruhatTits.dynamicUnipotentCompactOpenContainment k G hG
    (Dynamic.inverseCocharacter (CommGroupScheme.groupHom ζ ≫ i))

omit [Mono i.hom.hom.left] [Fintype (Weyl i)] [T2Space (RationalPoint k G.X)]
    [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
    [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
    [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
    [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)] in
/-- Exactness on the standard restriction side. -/
theorem aubertFaceTarget_exact (hex : RationalAubertExactStatement.{u,v}) :
    PreservesFiniteLengthShortExact (aubertFaceTarget.{u,v} hG i ν hi hν K) := by
  let := (hL).isAffineHom
  have hP := canonicalStandardJacquet_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K
  have he := hex k G hG T i ν hi hν
  refine PreservesFiniteLengthShortExact.comp
    (rationalAubertFunctor_preservesFiniteLength.{u,v} hG i ν hi hν) he.2.2.2.2.1 ?_
  refine PreservesFiniteLengthShortExact.comp hP ?_ (pullbackFunctor_preservesShortExact bK)
  exact jacquetFunctor_preservesShortExact (std K) (closedU K)
    (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
      i ν standardCocharacter hG hi hν K)

/-- The supportwise comparison as an isomorphism, assuming equality of the two
    image lengths at irreducibles and the exact Aubert theorem. -/
def rationalAubertFaceIso (hex : RationalAubertExactStatement.{u,v})
    (hs : ∀ X : aubertReps.{u,v} hG, X.IsIrreducible →
      repLength ((aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ).obj X).representation =
      repLength ((aubertFaceTarget.{u,v} hG i ν hi hν K).obj X).representation)
    (I : Finset (SimpleRoot i ν)) (A : aubertReps.{u,v} hG)
    (hA : rationalAubertSupport hG i ν hi hν I A) (hfl : A.HasFiniteLength) :
    (aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ).obj A ≅
      (aubertFaceTarget.{u,v} hG i ν hi hν K).obj A := by
  have hf := rationalAubertFunctor_preservesFiniteLength.{u,v} hG i ν hi hν A hfl
  have hp := canonicalStandardJacquet_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K
    ((DG).obj A) hf
  exact isoOfLengthComparison (aubertFaceSource_exact hG i ν hi hν K ζ hζ hex)
    (aubertFaceTarget_exact hG i ν hi hν K hex) hs A hfl
    (pullbackFunctor_preservesFiniteLength bK _ hp)
    (rationalAubertFaceApp.{u,v} hG i ν hi hν K n hn ζ hζ I A hA hfl)
    (rationalAubertFaceApp_surjective.{u,v} hG i ν hi hν K n hn ζ hζ I A hA hfl)

end Langlands.Aubert.General.RationalPointFamily
