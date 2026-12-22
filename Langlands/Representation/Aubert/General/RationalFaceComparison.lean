import Langlands.Representation.Aubert.General.RationalFaceRestriction
import Langlands.Representation.Aubert.General.RationalAubertRank
import Langlands.Representation.Aubert.General.RationalOppositeInductionDuality
import Langlands.Representation.Aubert.General.FaceRange

/-! # Comparing the rational Levi and ambient families of normalized terms -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Group.RelativeWeylIndexing FaceStage StandardComplex
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)]

local instance rationalFaceFieldT2 : T2Space k := BruhatTits.localField_t2Space k
local instance rationalFaceAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance rationalFaceTopology : TopologicalSpace (RationalPoint k G.X) := pointTopology

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]

/-- The standard rational family, with indices recording the removed roots. -/
def rationalFaceFamily : Complex.ParabolicFamily (SimpleRoot i ν) (RationalPoint k G.X) where
  P := removedFamily (parabolic i ν)
  M := removedFamily (levi i ν)
  U := removedFamily (unipotent i ν)
  dec s := isSemidirectDecomposition_of_standardCocharacterStatement i ν standardCocharacter
    hG hi hν (removedFamily id s)
  closed s := canonicalStandardUnipotent_isClosed hG i ν hi hν (removedFamily id s)
  unimod s := standardUnipotent_isUnimodular_of_standardCocharacterStatement i ν standardCocharacter
    hG hi hν (removedFamily id s) (canonicalStandardUnipotent_isClosed hG i ν hi hν _)
  anti := removedFamily_antitone (standardParabolic_monotone i ν standardParabolicOrder hG hi hν)
  mono := removedFamily_monotone (standardUnipotent_antitone i ν standardParabolicOrder hG hi hν)

theorem rationalFaceFamily_compact (s : Finset (SimpleRoot i ν)) :
    CompactSpace (Induction.LeftQuotient ((rationalFaceFamily hG i ν hi hν).P s)) :=
  compactSpace_leftQuotient_parabolic i ν BruhatTits.dynamicParabolicQuotientCompact
    standardCocharacter hG hi hν (removedFamily id s)

theorem rationalFaceFamily_limit (s : Finset (SimpleRoot i ν)) :
    Jacquet.Localization.IsLimitOfCompactSubgroups ((rationalFaceFamily hG i ν hi hν).U s) :=
  standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν (removedFamily id s)

variable [Mono i.hom.hom.left] [Fintype (Weyl i)] (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
  [Fintype (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

local instance rationalFaceLeviAffine : IsAffine (Standard.leviScheme i ν (rootSet i ν K)).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom
local instance rationalFaceLeviTopology :
    TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) := pointTopology

variable [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K

/-- The conjugated face for opposite induction. Its inner family belongs to
rational points of the standard Levi scheme, with their intrinsic roots. -/
def rationalFaceComparison :
    Comparison (rationalFaceFamily hL (iL) ν hiL hνL) (rationalFaceFamily hG i ν hi hν) := by
  let χ := Dynamic.inverseCocharacter (CommGroupScheme.groupHom ζ ≫ i)
  let d := opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ
  have hc := isClosed_oppositeUnipotent_localField i ζ
  have hM := ((standardCocharacter k G hG T i hi ν hν (rootSet i ν K)
    (rootSet_subset i ν K)).2 ζ hζ).2.1
  have eM : levi i ν K = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    change (standardLevi i ν (rootSet i ν K)).carrier _ = _
    rw [hM, Dynamic.centralizer_inverseCocharacter]
  have hp : Continuous d.projection :=
    IsSemidirectDecomposition.continuous_projection_of_levi_eq
      (dynamic_isSemidirectDecomposition χ (Over.mk (𝟙 _))) d eM (continuous_dynamic_projection k G χ)
  have hδ : IsUnimodularModulus (oppositeUnipotent i ζ) hc :=
    DynamicNormalization.dynamicUnipotent_isUnimodular k G hG _ hc
  have h0 := associatedFace_empty hG i ν hi hν K n hn ζ hζ
  exact comparisonOfRestriction (rationalFaceFamily hL (iL) ν hiL hνL)
    (rationalFaceFamily hG i ν hi hν) d hc hδ hp (leviRationalPointHomeomorph i ν K) n
    (associatedFaceEmbedding hG i ν hi hν K) (fun x => (h0 x).1) (fun x => (h0 x).2)
    (associatedFace_mem hG i ν hi hν K n hn) (rationalFaceFamily_limit hL (iL) ν hiL hνL)

theorem rationalFaceComparison_closed :
    IsClosed ((rationalFaceComparison hG i ν hi hν K n hn ζ hζ).Q : Set (RationalPoint k G.X)) :=
  isClosed_dynamic_parabolic k G (Dynamic.inverseCocharacter (CommGroupScheme.groupHom ζ ≫ i))

end Langlands.Aubert.General.RationalPointFamily
