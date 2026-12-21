import Langlands.Representation.Aubert.General.TerminalAdjunction
import Langlands.Representation.Aubert.General.RationalAubertRank
import Langlands.Representation.Aubert.General.RationalInductionDualityProof
import Langlands.Representation.Aubert.General.RationalStandardParabolicTransport

/-! # Transposition of terminal pairings on connected rational points -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
open MeasureTheory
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
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "modU" => standardUnipotent_isUnimodular i ν closedU
  (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν)
local notation "monoP" => standardParabolic_monotone i ν standardParabolicOrder hG hi hν
local notation "antiU" => standardUnipotent_antitone i ν standardParabolicOrder hG hi hν

open StandardComplex

/-- Standard parabolics of the connected rational group have integral induction
    duality realized by a measure on the whole group. -/
theorem standardIntegralDuality (I : Finset (aubertRoots hG i ν)) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
    letI : MeasurableSpace (RationalPoint k G.X) := borel _
    ∃ m : Measure (⊤ : Subgroup (RationalPoint k G.X)),
      ∃ E, IsNaturalIntegralDuality.{u,max (u+1) v} (decP I) (closedU I) ⊤ m E := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let hP := isClosed_standard_parabolic i ν standardCocharacter hG hi hν I
  let hm := continuous_standard_projection i ν standardCocharacter hG hi hν I
  have : CompactSpace (Induction.LeftQuotient (parabolic i ν I)) :=
    compactSpace_leftQuotient_parabolic i ν BruhatTits.dynamicParabolicQuotientCompact
      standardCocharacter hG hi hν I
  have : LocallyCompactSpace (parabolic i ν I) := hP.locallyCompactSpace
  have hmod := rationalParabolicModulus_of_reductiveUnimodularity rationalReductiveUnimodularity
    GroupScheme.dynamicCentralizerReductive
  obtain ⟨hunimod, hδ⟩ := hmod k G hG T i hi ν hν standardCocharacter I (closedU I) hP hm
  borelize (RationalPoint k G.X)
  exact exists_isNaturalIntegralDuality_of_compactSpace (decP I) (closedU I) hP hm hunimod hδ

variable [LinearOrder (aubertRoots hG i ν)]

/-- Right self-adjunction after applying the smooth contragredient to the
    terminal functor for support size `t`. -/
def rationalAubertRankAdjunction (t : ℕ) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
    let H := (rationalAubertRankFunctor.{u,v} hG i ν hi hν t).op ⋙ SmoothRep.contragredientFunctor
    H.rightOp ⊣ H := by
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
  borelize (RationalPoint k G.X)
  letI : ∀ s, CompactSpace (Induction.LeftQuotient (removedFamily (parabolic i ν) s)) := fun s =>
    compactSpace_leftQuotient_parabolic i ν BruhatTits.dynamicParabolicQuotientCompact
      standardCocharacter hG hi hν (removedFamily id s)
  exact Complex.terminalAdjunction.{u,u,max (u+1) v}
    (removedFamily (parabolic i ν)) (removedFamily (levi i ν)) (removedFamily (unipotent i ν))
    (fun s => decP (removedFamily id s)) (fun s => closedU (removedFamily id s))
    (fun s => modU (removedFamily id s)) (removedFamily_antitone monoP) (removedFamily_monotone antiU)
    (fun s => standardIntegralDuality.{u,v} hG i ν hi hν (removedFamily id s))
    (Fintype.card (SimpleRoot i ν) - t)

end Langlands.Aubert.General.RationalPointFamily
