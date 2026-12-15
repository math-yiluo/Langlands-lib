import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRaisedSegmentExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentFlagLines

/-! # Reduction to induction of a single centered real segment -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter
open VoganThetaParabolic Langlands.LocalFactor.Archimedean
open Langlands.Classification.SegmentProductCuspidalEmbedding
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
namespace SingleTranslation
open private grade mem_half from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentTranslation

/-- Identification of one centered segment quotient by the two-block flag and
its inducing differential. The coefficient includes the determinant twist. -/
def RealSingleSegmentInduction : Prop :=
  ∀ (k : ℕ) (δ : Block ℝ 2) (J : Block ℝ ((k+1)+(k+1))) (d : ComplexCharacterData),
    δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.induced d] →
    IsRealUnitaryDiscreteBlock (.induced d) →
    IsSegmentQuotient J δ k (by decide) (Nat.mul_two _) (-(k : ℝ)/2) →
    let E := glRealPairedLieMatrix (mergedComplexLeviPairing (k+1)) (mergedComplexLeviPairing_involutive (k+1))
    let g := mergedComplexLeviGrade (k+1)
    ∀ (Q : VoganThetaParabolic (glReal ((k+1)+(k+1)))) (D : ModuleRep.{0,0,0} Q.parabolicPair),
      (∀ A, A ∈ Q.lie ↔ (E A).BlockTriangular (OrderDual.toDual ∘ g)) →
      (∀ A : Q.lie, E (Q.levi.complexInclusion (Q.projection A)) = blockDiagonalPart ℂ g (E A.val)) →
      Nonempty (D.Space ≃ₗ[ℂ] ℂ) →
      (∀ A x, D.lieAction A x = realFlagTrace (shape (Nat.succ_pos k)) (segmentDiagonal k 0 d)
        (mergedComplexLeviPairing (k+1)) (mergedComplexLeviPairing_involutive (k+1)) A.val • x) →
      IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap Q.degree D (realBlockPairModule J)

private theorem tensor_scalar {K L : Type} [Group K] [TopologicalSpace K] [LieRing L] [LieAlgebra ℂ L]
    {P : HarishChandraPair K L} (D F : ModuleRep.{0,0,0} P) (X : L) (a b : ℂ)
    (ha : ∀ x, D.lieAction X x = a • x) (hb : ∀ y, F.lieAction X y = b • y)
    (v : D.Space ⊗[ℂ] F.Space) : tensorLieAction D.lieAction F.lieAction X v = (a+b) • v := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => rw [tensorLieAction_tmul, ha, hb, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, add_smul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

section
variable (k m : ℕ) (d : ComplexCharacterData)
local notation "r" => (k+1)
local notation "hr" => Nat.succ_pos k
local notation "B" => shape hr
local notation "S" => half hr 0
local notation "T" => half hr 1
local notation "c" => segmentDiagonal k m d
local notation "e" => mergedComplexLeviGrade r
local notation "σ" => mergedComplexLeviPairing r
local notation "hσ" => mergedComplexLeviPairing_involutive r

private theorem same_grade (i j : Fin (r+r)) (h : e i = e j) : blockIndex B i = blockIndex B j := by
  have hg (l : Fin (r+r)) : e l = if blockIndex B l = 0 then 1 else -1 := by
    obtain ⟨⟨a, u⟩, rfl⟩ := (B).indexEquiv.surjective l
    change e ((B).index a u) = if blockIndex B ((B).index a u) = 0 then 1 else -1
    rw [blockIndex_index]
    exact grade hr a u
  rw [hg, hg] at h
  generalize blockIndex B i = a at *
  generalize blockIndex B j = l at *
  fin_cases a <;> fin_cases l <;> simp_all

private theorem cancel_trace (X : (glReal (r+r)).complexLieAlgebra) :
    realFlagTrace B c σ hσ X + realSegmentExtremalLieScalar (m := m) σ hσ S T X =
      realFlagTrace B (segmentDiagonal k 0 d) σ hσ X := by
  have hh (a : Fin 2) : (half hr a).val = Finset.univ.filter (fun i => blockIndex B i = a) := by
    ext i
    simp [mem_half]
  unfold realFlagTrace realSegmentExtremalLieScalar
  rw [hh, hh, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize blockIndex B i = a
  fin_cases a <;> simp [segmentDiagonal] <;> ring

private theorem segmentFlag : RealFlagLine B c (powers r m d.weight) σ hσ e := by
  have h := flagLine hr m (d.exponent + k/2) (realDiscreteParameter (.induced d)) d.weight
    (by simp [realDiscreteParameter]; ring)
  have he : diagonal r m (d.exponent + k/2) (realDiscreteParameter (.induced d)) = c := by
    simp [diagonal, realDiscreteParameter, segmentDiagonal]
  rwa [he] at h

private theorem segmentLine (h : RealSingleSegmentInduction)
    (δ : Block ℝ 2) (J : Block ℝ (r+r)) (d' : ComplexCharacterData)
    (hδ : δ.IsIrreducibleAdmissible) (hp : IsRealLanglandsParameter δ [.induced d'])
    (hu : IsRealUnitaryDiscreteBlock (.induced d'))
    (hJ : IsSegmentQuotient J δ k (by decide) (Nat.mul_two _) (-(k : ℝ)/2))
    (hd : segmentDiagonal k 0 d' = c) :
    ∃ (Q : VoganThetaParabolic (glReal (r+r)))
      (hQ : ∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ A).BlockTriangular (OrderDual.toDual ∘ e))
      (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (D : ModuleRep.{0,0,0} Q.parabolicPair),
      RealPairedSegmentLine k m d J Q hQ α D Q.degree ∧
      ∀ A x, D.lieAction A x = realFlagTrace B c σ hσ A.val • x := by
  obtain ⟨Q,D,hQ,hP,hl,_,ha⟩ := segmentFlag k m d
  refine ⟨Q,hQ,realFlagLeviCharacter B c σ hσ e Q hP (same_grade k),D,
    ⟨hP,realFlagLeviCharacter_diagonal B c σ hσ e Q hP (same_grade k) hQ,hl,?_,?_⟩,ha⟩
  · intro A x
    rw [realFlagLeviCharacter_projection,ha]
  · apply h k δ J d' hδ hp hu hJ Q D hQ hP hl
    rwa [hd]
end

/-- The identification of individual segments suffices for the diagram at the point. -/
def RealSingleSegmentInductionReduction : Prop :=
  RealSingleSegmentInduction → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realSingleSegmentInductionReduction : RealSingleSegmentInductionReduction := by
  intro h
  apply realDiscreteSegmentLinesReduction
  intro k δ J d hδ hp hu hJ
  constructor
  · obtain ⟨Q,hQ,α,D,hD,_⟩ := segmentLine k 0 d h δ J d hδ hp hu hJ rfl
    exact ⟨Q,hQ,α,D,Q.degree,hD⟩
  intro m
  obtain ⟨hu',hd,δ',X,hδ',hp',ht,hX⟩ := realRaisedSegmentExistence k m d hu
  obtain ⟨Q,hQ,α,D,hD,ha⟩ := segmentLine k m d h δ' X (raisedData d m) hδ' hp' hu' hX hd
  refine ⟨m,δ',X,Q,hQ,α,D,Q.degree,le_rfl,hδ',ht,hX,hD,?_⟩
  apply h k δ J d hδ hp hu hJ Q _ hQ hD.1
  · obtain ⟨l⟩ := hD.2.2.1
    let f := realSegmentExtremalCoordinates (m := m) (half (Nat.succ_pos k) 0) (half (Nat.succ_pos k) 1)
    exact ⟨(TensorProduct.congr l f.symm).trans (TensorProduct.lid ℂ ℂ)⟩
  · intro A v
    rw [← cancel_trace k m d]
    exact tensor_scalar D _ A _ _ (ha A) (realSegmentExtremalCoefficient_lie_scalar
      _ _ _ (mergedComplexLeviGrade_reversed (k+1)) Q hQ _ _ (disjoint (Nat.succ_pos k))
      (grade_order (Nat.succ_pos k)) A) v

#check RealSingleSegmentInduction
#check RealSingleSegmentInductionReduction
end SingleTranslation
end Langlands.NormalizedIntertwining.Archimedean
