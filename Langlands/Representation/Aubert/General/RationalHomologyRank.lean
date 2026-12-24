import Langlands.Representation.Aubert.General.TerminalRetract
import Langlands.Representation.Aubert.General.RationalAubertFaceIso
import Langlands.Representation.Aubert.General.RationalAubertOrthogonal

/-! # Detecting the rational support size from homology -/


noncomputable section
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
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
local notation "modU" => standardUnipotent_isUnimodular i ν closedU
  (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν)
local notation "monoP" => standardParabolic_monotone i ν standardParabolicOrder hG hi hν
local notation "antiU" => standardUnipotent_antitone i ν standardParabolicOrder hG hi hν


variable [LinearOrder (aubertRoots hG i ν)]

open SmoothRep
local notation "rel" => aubertAssociation hG i ν hi

/-- Homology concentration for the standard rational complex, with degree
counting removed simple roots. -/
def RationalHomologyConcentratedAt (X : aubertReps.{u,v} hG) (m : ℕ) : Prop := by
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
  exact (StandardComplex.cutDiagram.{u,u,max (u+1) v} (parabolic i ν) (levi i ν)
    (unipotent i ν) decP closedU modU monoP antiU X).HomologyConcentratedAt m

/-- A finite length summand on a support of the wrong size must vanish. -/
theorem subsingleton_of_rationalHomologyConcentratedAt (hex : RationalAubertExactStatement.{u,v})
    {X Y : aubertReps.{u,v} hG} {m : ℕ}
    (hx : RationalHomologyConcentratedAt hG i ν hi hν X m)
    (f : Y ⟶ X) (g : X ⟶ Y) (e : f ≫ g = 𝟙 Y)
    (I : Finset (aubertRoots hG i ν)) (hy : rationalAubertSupport hG i ν hi hν I Y)
    (hne : rationalAubertDegree hG i ν hi I ≠ m) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    Y.HasFiniteLength → Subsingleton Y := by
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
  intro hY
  let d := Complex.terminalDegree I
  have hz : Subsingleton (StandardComplex.degreeObject.{u,u,max (u+1) v}
      (parabolic i ν) (levi i ν) (unipotent i ν) decP closedU Y (d+1)) := by
    refine StandardComplex.degree_subsingleton_above.{u,u,max (u+1) v} (parabolic i ν)
      (levi i ν) (unipotent i ν) decP closedU I Y ?_ _ (Nat.lt_succ_self d)
    intro K hK
    refine rationalSupportCategoryJacquetVanishing.{u,v} k G hG T i hi ν hν standardCocharacter
      standardLeviIntersection roots normCmp centCmp closedU closedM I K ?_ Y hy
    intro L n hLK hIL _
    exact hK.not_ge ((rootAssociation_card_eq i ν normCmp centCmp hIL).trans_le
      (Finset.card_le_card hLK))
  have ht : Subsingleton (canonicalRationalTerminalObject.{u,v} hG i ν hi hν Y d) := by
    exact Complex.terminal_subsingleton_of_retract.{u,u,max (u+1) v}
      (StandardComplex.removedFamily (parabolic i ν))
      (StandardComplex.removedFamily (levi i ν)) (StandardComplex.removedFamily (unipotent i ν))
      (fun s => decP (StandardComplex.removedFamily id s)) (fun s => closedU (StandardComplex.removedFamily id s))
      (fun s => modU (StandardComplex.removedFamily id s)) (StandardComplex.removedFamily_antitone monoP)
      (StandardComplex.removedFamily_monotone antiU) f g e hne hx hz
  have ha : Subsingleton ((rationalAubertFunctor.{u,v} hG i ν hi hν).obj Y) :=
    (hom_hom_injective (rationalAubertIsoTerminal.{u,v} hG i ν hi hν I hy)).subsingleton
  exact repLength_eq_zero_iff.mp ((rationalAubertFunctor_length hG i ν hi hν hex Y hY).symm.trans
    (repLength_eq_zero_iff.mpr ha))

/-- Every irreducible subquotient has the support size complementary to the
unique possible homology degree. -/
theorem rationalAubertRank_of_homology (hex : RationalAubertExactStatement.{u,v})
    (X : aubertReps.{u,v} hG) (m : ℕ)
    (hx : RationalHomologyConcentratedAt hG i ν hi hν X m) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    X.HasFiniteLength → rationalAubertRank hG i ν hi hν (Nat.card (aubertRoots hG i ν) - m) X := by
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
  intro hX π hπ hs
  obtain ⟨I,hI⟩ := rationalAubertSeries_exists.{u,v} hG i ν hi hν π hπ
  refine ⟨I,?_,hI⟩
  suffices hd : rationalAubertDegree hG i ν hi I = m by
    rw [← hd, Nat.card_eq_fintype_card]
    exact (Nat.sub_sub_self (Finset.card_le_univ I)).symm
  by_contra hne
  let q := Quotient.mk rel I
  let H := rationalAubertDecomposition.{u,v} hG i ν hi hν
  have eq : (rel).r q.out I := Quotient.exact (Quotient.out_eq q)
  have hy := rationalAubertSupport_associated hG i ν hi hν q.out I eq _
    (blockObject_mem H q X)
  have hz := subsingleton_of_rationalHomologyConcentratedAt.{u,v} hG i ν hi hν hex hx
    (blockIn H q X) (blockProj H q X) (blockIn_proj H q X) I hy hne
    (blockFunctor_preservesFiniteLength H q X hX)
  have hπ' := rationalAubertSupport_associated hG i ν hi hν I q.out ((rel).iseqv.symm eq) π
    (rationalAubertSeries_support hG i ν hi hν I hI)
  have hp := subsingleton_of_blockObject_subsingleton H q hπ' hs hz
  exact zero_ne_one (((repLength_eq_zero_iff (ρ := π.representation)).mpr hp).symm.trans
    (repLength_eq_one_iff.mpr hπ))

end Langlands.Aubert.General.RationalPointFamily
