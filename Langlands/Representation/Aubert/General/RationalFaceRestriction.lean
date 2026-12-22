import Langlands.Representation.Aubert.General.RationalFaceRoots
import Langlands.Representation.Aubert.General.FaceGeometry
import Langlands.Representation.Aubert.General.CanonicalRationalStructure
import Langlands.Representation.Aubert.General.RationalAssociatedParabolicRestriction
import Langlands.Representation.Aubert.General.RationalAssociatedOppositeJacquetTransport

/-! # The associated face and its rational subgroup tests -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u
open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Group.RelativeWeylIndexing CutComplex FaceStage
open Langlands.AlgebraicGeometry.PointTopology

private theorem map_back {A B C : Type*} (a : A ≃ B) (e : C ≃ B) (I : Finset A) :
    e.finsetCongr (I.map (a.trans e.symm).toEmbedding) = I.map a.toEmbedding := by
  change (I.map _).map e.toEmbedding = _
  rw [map_map]
  congr 1
  ext x
  exact e.apply_symm_apply (a x)

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [Fintype (SimpleRoot i ν)] [Fintype (Weyl i)] [LinearOrder (SimpleRoot i ν)]
  (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]

local notation "cs" => canonicalCoxeterSystem hG i hi ν hν
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
local notation "L" => Standard.leviScheme i ν (rootSet i ν K)

/-- Embed the intrinsic Levi roots into the associated subset using the inverse
of the bijection determined by the longest representative. -/
def associatedFaceEmbedding : SimpleRoot (iL) ν ↪ SimpleRoot i ν :=
  rootEmbedding (associatedSubset cs K)
    ((faceLeviRootEquiv i ν hG hi hν K).trans (associatedSimpleEquiv cs K).symm)

local notation "eK" => associatedFaceEmbedding hG i ν hi hν K

variable [Fintype (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)

include hn in
/-- The empty inner face gives the coarse opposite groups after conjugation. -/
theorem associatedFace_empty (ζ : cocharacterLattice T)
    (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ) (x : rationalPoints G) :
    (x ∈ parabolic i ν (univ \ face eK ∅) ↔
      (n : rationalPoints G) * x * (n : rationalPoints G)⁻¹ ∈ oppositeParabolic i ζ) ∧
    (x ∈ unipotent i ν (univ \ face eK ∅) ↔
      (n : rationalPoints G) * x * (n : rationalPoints G)⁻¹ ∈ oppositeUnipotent i ζ) := by
  unfold associatedFaceEmbedding
  rw [retained_rootEmbedding_empty]
  have h := associatedOpposite_mem_of_pointRootSigns i ν
    (canonicalPointNormalizerComparison hG i hi) (canonicalPointCentralizerComparison hG i hi)
    cs (canonicalRootLengthComparison hG i hi ν hν)
    (canonicalPositiveSimpleReflectionComparison hG i hi ν hν)
    (canonicalMinimalityLengthCriterion hG i hi ν hν) (canonicalAssociatedSubsetLaws hG i hi ν hν)
    hG hi hν (relativeRootSystem k G hG T i hi) standardCocharacter K n hn ζ hζ x
  exact ⟨h.1, h.2.2⟩

local instance faceAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance faceTopology : TopologicalSpace (rationalPoints G) := pointTopology
local instance faceLeviAffine : IsAffine (Standard.leviScheme i ν (rootSet i ν K)).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom
local instance faceLeviTopology : TopologicalSpace (rationalPoints (Standard.leviScheme i ν (rootSet i ν K))) := pointTopology

include hn in
/-- Within the coarse Levi, each intrinsic subgroup is the restriction of the
conjugate of its associated face subgroup. -/
theorem associatedFace_mem (s : Finset (SimpleRoot (iL) ν)) (z : rationalPoints (L)) :
    (z ∈ parabolic (iL) ν (univ \ s) ↔
      (n : rationalPoints G)⁻¹ * (leviRationalPointHomeomorph i ν K z : rationalPoints G) *
        (n : rationalPoints G) ∈ parabolic i ν (univ \ face eK s)) ∧
    (z ∈ unipotent (iL) ν (univ \ s) ↔
      (n : rationalPoints G)⁻¹ * (leviRationalPointHomeomorph i ν K z : rationalPoints G) *
        (n : rationalPoints G) ∈ unipotent i ν (univ \ face eK s)) := by
  unfold associatedFaceEmbedding
  rw [retained_rootEmbedding]
  have h := associatedRestrictedParabolic_unipotent_mem i ν
    (canonicalPointNormalizerComparison hG i hi) (canonicalPointCentralizerComparison hG i hi)
    cs (canonicalRootLengthComparison hG i hi ν hν)
    (canonicalPositiveSimpleReflectionComparison hG i hi ν hν)
    (canonicalMinimalityLengthCriterion hG i hi ν hν) (canonicalAssociatedSubsetLaws hG i hi ν hν)
    hG hi hν standardCocharacter K
    ((univ \ s).map ((faceLeviRootEquiv i ν hG hi hν K).trans
      (associatedSimpleEquiv cs K).symm).toEmbedding) n hn (leviRationalPointHomeomorph i ν K z)
  rw [associatedFinsetEquiv, map_back] at h
  have hz := faceLevi_mem i ν hG hi hν K (univ \ s) z
  exact ⟨hz.1.trans h.1, hz.2.trans h.2⟩

end Langlands.Aubert.General.RationalPointFamily
