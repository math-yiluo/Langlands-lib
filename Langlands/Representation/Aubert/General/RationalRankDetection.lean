import Langlands.Representation.Aubert.General.RationalAubertRank
import Langlands.Representation.Aubert.General.RationalSupportCategoryIrreducibleJacquetDetectionProof
import Langlands.Representation.Aubert.General.SupportCategoryReductions
import Langlands.Representation.Aubert.General.SupportCategoryExactnessReduction
import Langlands.Representation.Filtration.SubquotientAlgebraProof

/-! # Detection of zero and surjectivity at fixed cuspidal rank -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "normCmp" => canonicalPointNormalizerComparison hG i hi
local notation "centCmp" => canonicalPointCentralizerComparison hG i hi
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "closedM" => canonicalStandardLevi_isClosed i ν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "limitU" => standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν

/-- Normalized restriction in the rational standard chart, with values on the literal Levi. -/
def rationalAubertJacquet (J : Finset (aubertRoots hG i ν)) :=
  letI := hG.isAffineHom
  letI := hi.isSplitSubtorus.mono
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  letI : Smooth G.X.hom := hG.smooth
  letI : T2Space k := BruhatTits.localField_t2Space k
  letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  letI : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  letI : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  jacquetFunctor.{u,max (u+1) v} (decP J) (closedU J)

open SmoothRep

/-- An object of rank `t` with all its rank `t` Jacquet modules zero vanishes. -/
theorem rationalAubertRank_zero (t : ℕ) (X : aubertReps.{u,v} hG)
    (hX : rationalAubertRank hG i ν hi hν t X)
    (hz : ∀ J : Finset (aubertRoots hG i ν), J.card = t →
      Subsingleton ((rationalAubertJacquet.{u,v} hG i ν hi hν J).obj X)) : Subsingleton X := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  by_contra hne
  have := not_subsingleton_iff_nontrivial.mp hne
  obtain ⟨π, hπ, hπX⟩ := exists_isIrreducible_isSubquotient_of_nontrivial X
  obtain ⟨I, hIt, hI⟩ := hX π hπ hπX
  obtain ⟨J, n, hn, _, hnt⟩ := rationalSupportCategoryIrreducibleJacquetDetection.{u,v}
    k G hG T i hi ν hν standardCocharacter standardLeviIntersection roots normCmp centCmp
    closedU closedM I π hπ (rationalAubertSeries_support hG i ν hi hν I hI)
  have hJ := (rootAssociation_card_eq i ν normCmp centCmp hn).symm.trans hIt
  exact not_subsingleton_iff_nontrivial.mpr hnt
    (jacquet_subsingleton_of_isSubquotient (decP J) (closedU J) (limitU J) hπX (hz J hJ))

/-- Above the number of simple roots the rank subcategory contains only zero objects. -/
theorem rationalAubertRank_zero_of_lt (t : ℕ) (X : aubertReps.{u,v} hG)
    (hX : rationalAubertRank hG i ν hi hν t X)
    (ht : Nat.card (aubertRoots hG i ν) < t) : Subsingleton X := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  apply rationalAubertRank_zero hG i ν hi hν t X hX
  intro J hJ
  rw [Nat.card_eq_fintype_card, ← hJ] at ht
  exact (not_lt_of_ge J.card_le_univ ht).elim

/-- To test surjectivity onto an object of rank `t` it suffices to restrict
at each retained set of size `t`. There is no rank condition on the source. -/
theorem rationalAubertRank_surjective (t : ℕ) {X Y : aubertReps.{u,v} hG}
    (f : X ⟶ Y) (hY : rationalAubertRank hG i ν hi hν t Y) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    (∀ J : Finset (aubertRoots hG i ν), J.card = t →
      Function.Surjective (hom ((rationalAubertJacquet.{u,v} hG i ν hi hν J).map f))) →
    Function.Surjective (hom f) := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  intro hf
  have hr : rationalAubertRank hG i ν hi hν t (cokernel f) := fun π hπ hπQ =>
    hY π hπ (smoothSubquotientTransitivity ℂ _ Y (cokernel f) π hπQ
      (quotient_isQuotient (hom f).range).isSubquotient)
  suffices hQ : Subsingleton (cokernel f) by
    intro y
    exact (Submodule.Quotient.mk_eq_zero (hom f).range.toSubmodule).mp
      (show hom (cokernelπ f) y = 0 from Subsingleton.elim _ _)
  apply rationalAubertRank_zero hG i ν hi hν t (cokernel f) hr
  intro J hJ
  let r := jacquetFunctor.{u,max (u+1) v} (decP J) (closedU J)
  have hq := ExactnessDetection.map_surjective r
    (jacquetFunctor_map_isShortExact (decP J) (closedU J) (limitU J))
    (cokernelπ f) (mkQ_surjective _ _)
  have he := ExactnessDetection.map_exact r
    (jacquetFunctor_map_isShortExact (decP J) (closedU J) (limitU J))
    f (cokernelπ f) (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _))
  have hz (x : r.obj (cokernel f)) : x = 0 := by
    obtain ⟨y, rfl⟩ := hq x
    obtain ⟨a, ha⟩ := hf J hJ y
    exact (he y).mpr ⟨a, ha⟩
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Langlands.Aubert.General.RationalPointFamily
