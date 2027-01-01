import Langlands.Representation.Aubert.General.DeligneLusztigComplex
import Langlands.Representation.Aubert.General.RationalAubertSupportIso
import Langlands.Representation.Aubert.General.CanonicalRationalCorrectedTheorem36Proof
import Langlands.Representation.Aubert.General.RationalSupportCategoryJacquetVanishingProof
import Langlands.Representation.Aubert.General.TerminalRetract

/-! # Cohomology of the Deligne–Lusztig complex on rational support categories -/

noncomputable section
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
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
local notation "modU" => standardUnipotent_isUnimodular i ν closedU
  (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν)
local notation "monoP" => standardParabolic_monotone i ν standardParabolicOrder hG hi hν
local notation "antiU" => standardUnipotent_antitone i ν standardParabolicOrder hG hi hν

variable [LinearOrder (aubertRoots hG i ν)]

open StandardComplex

/-- The cochain complex for the actual standard rational parabolics. -/
def rationalDL : aubertReps.{u,v} hG ⥤ CochainComplex (aubertReps.{u,v} hG) ℕ := by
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
  exact Complex.cochainFunctor.{u,u,max (u+1) v}
    (removedFamily (parabolic i ν)) (removedFamily (levi i ν)) (removedFamily (unipotent i ν))
    (fun s => decP (removedFamily id s)) (fun s => closedU (removedFamily id s))
    (fun s => modU (removedFamily id s)) (removedFamily_antitone monoP) (removedFamily_monotone antiU)

/-- The categorical cohomology of the signed complex, indexed by removed roots. -/
def rationalDLCohomology (q : ℕ) : aubertReps.{u,v} hG ⥤ aubertReps.{u,v} hG :=
  rationalDL.{u,v} hG i ν hi hν ⋙ HomologicalComplex.homologyFunctor _ _ q

variable (I : Finset (aubertRoots hG i ν))

/-- No term can occur beyond the degree belonging to the support. -/
theorem rationalDL_subsingleton_above (X : aubertReps.{u,v} hG)
    (hX : rationalAubertSupport hG i ν hi hν I X) (q : ℕ)
    (hq : rationalAubertDegree hG i ν hi I < q) :
    Subsingleton (((rationalDL.{u,v} hG i ν hi hν).obj X).X q) := by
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
  refine StandardComplex.degree_subsingleton_above.{u,u,max (u+1) v} (parabolic i ν)
    (levi i ν) (unipotent i ν) decP closedU I X ?_ q hq
  intro K hK
  refine rationalSupportCategoryJacquetVanishing.{u,v} k G hG T i hi ν hν standardCocharacter
    standardLeviIntersection roots normCmp centCmp closedU closedM I K ?_ X hX
  intro L n hLK hIL _
  exact hK.not_ge ((rootAssociation_card_eq i ν normCmp centCmp hIL).trans_le
    (Finset.card_le_card hLK))

/-- Cohomology on a full support category vanishes outside its specified degree. -/
theorem rationalDLCohomology_isZero (X : aubertReps.{u,v} hG)
    (hX : rationalAubertSupport hG i ν hi hν I X) (q : ℕ)
    (hq : q ≠ rationalAubertDegree hG i ν hi I) :
    IsZero ((rationalDLCohomology.{u,v} hG i ν hi hν q).obj X) := by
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
  rcases hq.lt_or_gt with hlt | hgt
  · exact Complex.isZero_cochain_homology.{u,u,max (u+1) v}
      (removedFamily (parabolic i ν)) (removedFamily (levi i ν)) (removedFamily (unipotent i ν))
      (fun s => decP (removedFamily id s)) (fun s => closedU (removedFamily id s))
      (fun s => modU (removedFamily id s)) (removedFamily_antitone monoP) (removedFamily_monotone antiU)
      X q (canonicalRationalCorrectedTheorem36.{u,v} k G hG T i hi ν hν I X hX q hlt)
  · let K := (rationalDL.{u,v} hG i ν hi hν).obj X
    have : Subsingleton (K.X q) := rationalDL_subsingleton_above hG i ν hi hν I X hX q hgt
    have hz : IsZero (K.X q) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      ext x
      exact Subsingleton.elim _ _
    exact (K.exactAt_iff_isZero_homology q).mp (ShortComplex.exact_of_isZero_X₂ _ hz)

/-- Functorial identification with the quotient by the actual incoming map. -/
def rationalDLCohomologyIsoSharp :
    (rationalAubertSupport.{u,v} hG i ν hi hν I).ι ⋙
        rationalDLCohomology.{u,v} hG i ν hi hν (rationalAubertDegree hG i ν hi I) ≅
      (rationalAubertSupport.{u,v} hG i ν hi hν I).ι ⋙
        canonicalRationalSharpFunctor.{u,v} hG i ν hi hν I := by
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
  exact Complex.cohomologyIsoTerminal.{u,u,max (u+1) v}
    (removedFamily (parabolic i ν)) (removedFamily (levi i ν)) (removedFamily (unipotent i ν))
    (fun s => decP (removedFamily id s)) (fun s => closedU (removedFamily id s))
    (fun s => modU (removedFamily id s)) (removedFamily_antitone monoP) (removedFamily_monotone antiU)
    (rationalAubertDegree hG i ν hi I) (rationalAubertSupport.{u,v} hG i ν hi hν I)
    (fun X hX => rationalDL_subsingleton_above hG i ν hi hν I X hX _ (Nat.lt_succ_self _))

/-- Identification with the assembled action on every object and map in the support. -/
def rationalDLCohomologyIsoAubert :
    (rationalAubertSupport.{u,v} hG i ν hi hν I).ι ⋙
        rationalDLCohomology.{u,v} hG i ν hi hν (rationalAubertDegree hG i ν hi I) ≅
      (rationalAubertSupport.{u,v} hG i ν hi hν I).ι ⋙ rationalAubertFunctor.{u,v} hG i ν hi hν :=
  rationalDLCohomologyIsoSharp hG i ν hi hν I ≪≫ (rationalAubertSupportIso hG i ν hi hν I).symm

end Langlands.Aubert.General.RationalPointFamily
