import Langlands.Representation.Aubert.Twisted.RigidFace
import Langlands.Representation.Aubert.Twisted.RankFace
import Langlands.GroupScheme.Rational.RelativeTitsSystemProof
import Langlands.TraceFormula.TwistedParabolic.RationalProof

/-! # The action on the rational face from the inducing parabolic -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open CategoryTheory
universe u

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


omit [Mono i.hom.hom.left] in
/-- Distinct sets of removed roots give distinct parabolics on rational points. -/
theorem rationalFaceFamily_injective :
    letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
    Function.Injective (rationalFaceFamily hG i ν hi hν).P := by
  let _ := hi.isSplitSubtorus.mono
  let _ := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  intro s t h
  have h' : rootSet i ν (univ \ s) = rootSet i ν (univ \ t) := by
    apply Set.Subset.antisymm
    · exact TraceFormula.TwistedParabolic.subset_of_standardParabolicPoints_le hG hi hν
        (rootSet_subset i ν _) (rootSet_subset i ν _) h.le
    · exact TraceFormula.TwistedParabolic.subset_of_standardParabolicPoints_le hG hi hν
        (rootSet_subset i ν _) (rootSet_subset i ν _) h.symm.le
  have e := rootSet_injective i ν h'
  ext x
  simpa using (Finset.ext_iff.mp e x).not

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

local notation "rootsL" => relativeRootSystem k _ hL T (iL) hiL
local notation "bK" => leviRationalPointHomeomorph i ν K
local notation "cmp" => rationalFaceComparison hG i ν hi hν K n hn ζ hζ

/-- For the rational comparison only the compatibility on the coarse
opposite parabolic needs to be supplied to recover the face action. -/
def rationalFaceActionOfLevi
    (f : letI := (hiL).isSplitSubtorus.mono
         rationalFamilyTwist hL (iL) ν hiL hνL)
    (g : rationalFamilyTwist hG i ν hi hν)
    (L : LeviCompatibility (oppositeParabolic i ζ) (oppositeUnipotent i ζ) bK g.θ f.θ) :
    rationalFaceAction hG i ν hi hν K n hn ζ hζ := by
  letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  letI := (hiL).isSplitSubtorus.mono
  letI := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  refine FaceAction.ofTits (cmp) f g L (relativeTitsSystem k G hG T i hi ν hν).isTitsSystem
    ?_ (rationalFaceFamily_injective hG i ν hi hν)
  intro s
  rw [← rootSet_empty i ν]
  exact standardParabolic_monotone i ν standardParabolicOrder hG hi hν (Finset.empty_subset _)

end Langlands.Aubert.General.RationalPointFamily
