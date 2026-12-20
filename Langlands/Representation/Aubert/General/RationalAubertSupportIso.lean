import Langlands.Representation.Aubert.General.RationalAubertFunctor

/-! # Comparison with the terminal quotient on each rational support -/

noncomputable section
set_option maxHeartbeats 1800000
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
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "modU" => standardUnipotent_isUnimodular i ν closedU
  (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν)
local notation "monoP" => standardParabolic_monotone i ν standardParabolicOrder hG hi hν
local notation "antiU" => standardUnipotent_antitone i ν standardParabolicOrder hG hi hν

local notation "rel" => aubertAssociation hG i ν hi

/-- Association gives a bijection of the indexing subsets. -/
theorem aubertAssociation_card (I J : Finset (aubertRoots hG i ν))
    (e : (rel).r I J) : I.card = J.card := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  obtain ⟨n, hn⟩ := e
  exact rootAssociation_card_eq i ν normCmp centCmp hn

/-- The degree in the complex indexed by sets of removed simple roots. -/
abbrev rationalAubertDegree (I : Finset (aubertRoots hG i ν)) : ℕ := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  exact Complex.terminalDegree I

variable [LinearOrder (aubertRoots hG i ν)]

/-- Comparison with the sharp functor at any given support of the input. -/
def rationalAubertIsoSharp (I : Finset (aubertRoots hG i ν)) {X : aubertReps.{u,v} hG}
    (hX : rationalAubertSupport hG i ν hi hν I X) :
    (rationalAubertFunctor.{u,v} hG i ν hi hν).obj X ≅
      (canonicalRationalSharpFunctor.{u,v} hG i ν hi hν I).obj X := by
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
  exact StandardComplex.assembledSharpIso.{u,u,max (u+1) v}
    (parabolic i ν) (levi i ν) (unipotent i ν) decP closedU modU monoP antiU
    (rationalAubertSupport.{u,v} hG i ν hi hν) rel (rationalAubertDecomposition.{u,v} hG i ν hi hν)
    (rationalAubertSupport_associated.{u,v} hG i ν hi hν) (aubertAssociation_card hG i ν hi) I hX

theorem rationalAubertIsoSharp_natural (I : Finset (aubertRoots hG i ν))
    {X Y : aubertReps.{u,v} hG} (hX : rationalAubertSupport hG i ν hi hν I X)
    (hY : rationalAubertSupport hG i ν hi hν I Y) (f : X ⟶ Y) :
    (rationalAubertFunctor.{u,v} hG i ν hi hν).map f ≫ (rationalAubertIsoSharp hG i ν hi hν I hY).hom =
      (rationalAubertIsoSharp hG i ν hi hν I hX).hom ≫
        (canonicalRationalSharpFunctor.{u,v} hG i ν hi hν I).map f := by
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
  exact StandardComplex.assembledSharpIso_natural.{u,u,max (u+1) v}
    (parabolic i ν) (levi i ν) (unipotent i ν) decP closedU modU monoP antiU
    (rationalAubertSupport.{u,v} hG i ν hi hν) rel (rationalAubertDecomposition.{u,v} hG i ν hi hν)
    (rationalAubertSupport_associated.{u,v} hG i ν hi hν) (aubertAssociation_card hG i ν hi) I hX hY f

/-- On the full support category the comparison is a natural isomorphism. -/
def rationalAubertSupportIso (I : Finset (aubertRoots hG i ν)) :
    (rationalAubertSupport.{u,v} hG i ν hi hν I).ι ⋙ rationalAubertFunctor hG i ν hi hν ≅
      (rationalAubertSupport.{u,v} hG i ν hi hν I).ι ⋙ canonicalRationalSharpFunctor hG i ν hi hν I :=
  NatIso.ofComponents (fun X => rationalAubertIsoSharp hG i ν hi hν I X.property)
    (fun {X Y} f => rationalAubertIsoSharp_natural hG i ν hi hν I X.property Y.property f.hom)

/-- The same comparison expressed with the cokernel in removed-root degree `r - |I|`. -/
def rationalAubertIsoTerminal (I : Finset (aubertRoots hG i ν)) {X : aubertReps.{u,v} hG}
    (hX : rationalAubertSupport hG i ν hi hν I X) :
    (rationalAubertFunctor.{u,v} hG i ν hi hν).obj X ≅
      canonicalRationalTerminalObject.{u,v} hG i ν hi hν X (rationalAubertDegree hG i ν hi I) :=
  rationalAubertIsoSharp hG i ν hi hν I hX

end Langlands.Aubert.General.RationalPointFamily
