import Langlands.Representation.Aubert.Connected.Parabolic
import Langlands.Representation.Aubert.General.RationalRankDetection

/-! # Full support size and the finite-length cuspidal category -/

noncomputable section
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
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

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "normCmp" => canonicalPointNormalizerComparison hG i hi
local notation "centCmp" => canonicalPointCentralizerComparison hG i hi
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "closedM" => canonicalStandardLevi_isClosed i ν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "limitU" => standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν

/-- Finite length together with vanishing for every proper standard parabolic. -/
def cuspidalProperty : ObjectProperty (aubertReps.{u,v} hG) := by
  let := hi.isSplitSubtorus.mono
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  exact fun X => X.HasFiniteLength ∧ IsCuspidal (parabolic i ν) (levi i ν) (unipotent i ν)
    decP closedU X

/-- No standard Jacquet module below the support size survives. -/
theorem jacquet_zero_of_card_lt (X : aubertReps.{u,v} hG)
    (hx : rationalFiniteRank.{u,v} hG i ν hi hν t X)
    (K : Finset (SimpleRoot i ν)) (hk : K.card < t) :
    Subsingleton ((rationalAubertJacquet.{u,v} hG i ν hi hν K).obj X) := by
  let h := aubertLeviScheme_isConnectedReductive hG i ν hi hν K
  let := h.isAffineHom
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  have hy := rationalStandardJacquet_rank.{u,v} hG i ν hi hν K t X hx.2 hx.1
  have hc := levi_card hG i ν hi hν K.card ⟨K, rfl⟩
  exact rationalAubertRank_zero_of_lt.{u,v} h (leviAubertTorus hG i ν K) ν
    (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
    (leviAubertTorus_isGenericCocharacter hG i ν hi hν K) t _ hy.2 (hc.trans_lt hk)

/-- The full support stratum consists exactly of finite-length cuspidal objects. -/
theorem full_rank_eq_cuspidal (ht : Nat.card (SimpleRoot i ν) = t) :
    rationalFiniteRank.{u,v} hG i ν hi hν t = cuspidalProperty.{u,v} hG i ν hi hν := by
  let := hi.isSplitSubtorus.mono
  let := hG.smooth
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  rw [Nat.card_eq_fintype_card] at ht
  funext X
  apply propext
  constructor
  · intro hx
    refine ⟨hx.1, fun J => jacquet_zero_of_card_lt hG i ν hi hν t X hx J.val ?_⟩
    rw [← ht, ← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr J.property)
  · rintro ⟨hf, hc⟩
    refine ⟨hf, ?_⟩
    intro π hπ hπX
    obtain ⟨I, hI⟩ := rationalAubertSeries_exists.{u,v} hG i ν hi hν π hπ
    refine ⟨I, ?_, hI⟩
    obtain ⟨J, n, hn, _, hnt⟩ := rationalSupportCategoryIrreducibleJacquetDetection.{u,v}
      k G hG T i hi ν hν standardCocharacter standardLeviIntersection roots normCmp centCmp
      closedU closedM I π hπ (rationalAubertSeries_support hG i ν hi hν I hI)
    have hJ : J = Finset.univ := by
      by_contra hne
      exact not_subsingleton_iff_nontrivial.mpr hnt
        (jacquet_subsingleton_of_isSubquotient (decP J) (closedU J) (limitU J) hπX
          (hc ⟨J, hne⟩))
    rw [rootAssociation_card_eq i ν normCmp centCmp hn, hJ, Finset.card_univ, ht]

variable (K : Index i ν t)

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν (Subtype.val K)
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν (Subtype.val K))
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi (Subtype.val K)
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν (Subtype.val K)
local notation "zK" => standardCocharacterForDuality i ν standardCocharacter hG hi hν (Subtype.val K)

/-- The identification of each factor retains the same representations and maps. -/
def leviCuspidalEquivalence :
    haveI := (hL).isAffineHom
    LeviRank.{u,v} hG i ν hi hν t K ≌
      (cuspidalProperty.{u,v} hL (iL) ν hiL hνL).FullSubcategory := by
  let := (hL).isAffineHom
  exact ObjectProperty.fullSubcategoryCongr
    (full_rank_eq_cuspidal.{u,v} hL (iL) ν hiL hνL t (levi_card hG i ν hi hν t K))

end Langlands.Aubert.General.RationalPointFamily.Connected
