import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPositiveSingletonFunctional

/-! # Central projection for translation of one real discrete series -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter
open VoganThetaParabolic Langlands.LocalFactor.Archimedean
open Langlands.Classification.SegmentProductCuspidalEmbedding
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
open private identify transport from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentHead
open private same_grade tensor_scalar from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentInduction
open private singleQuotientData from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentQuotient
open private PositiveLine positive_re positiveBounds positiveFixed positive_cancel_trace from Langlands.Representation.NormalizedIntertwining.Archimedean.RealPositiveSegmentReduction

namespace Singleton
local notation "σ" => mergedComplexLeviPairing 1
local notation "hσ" => mergedComplexLeviPairing_involutive 1
local notation "e" => mergedComplexLeviGrade 1
local notation "B" => shape (Nat.succ_pos 0)
local notation "S" => half (Nat.succ_pos 0) 1
local notation "T" => half (Nat.succ_pos 0) 0

variable (δ J : Block ℝ 2) (d : ComplexCharacterData)
  (hδ : δ.IsIrreducibleAdmissible) (hp : IsRealLanglandsParameter δ [.induced d])
  (hu : IsRealUnitaryDiscreteBlock (.induced d))
  (hJ : IsSegmentQuotient J δ 0 (by decide) (Nat.mul_two 1) (-((0 : ℕ) : ℝ)/2))
include hδ hp hu hJ in
theorem singletonInduction (Q : VoganThetaParabolic (glReal 2)) (W : ModuleRep.{0,0,0} Q.parabolicPair)
    (hQ : ∀ Y, Y ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ Y).BlockTriangular (OrderDual.toDual ∘ e))
    (hP : ∀ Y : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection Y)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ Y.val))
    (hl : Nonempty (W.Space ≃ₗ[ℂ] ℂ))
    (ha : ∀ Y x, W.lieAction Y x = realFlagTrace B (positiveDiagonal 0 0 d) σ hσ Y.val • x) :
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap Q.degree W (realBlockPairModule J) := by
  obtain ⟨X,hX,hχ⟩ := realPositiveSegmentCohomology 0 d Q W Q.degree hQ hP hl ha
  obtain ⟨hi,f,hf,hn⟩ := positiveSingletonHead d δ hδ hp hu Q W hQ hP hl ha X hX hχ
  have hd : ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t := ⟨_,RealBlock.induced d,hp,hu,rfl⟩
  obtain ⟨u,hv,hb⟩ := identify 0 δ J hδ hd hJ X hi f hf hn
  exact transport (Y := realBlockPairModule J) Q W hX u hv hb

variable (s : ℂ) (m : ℕ)
local notation "c" => positiveDiagonal 0 m d
local notation "t" => realDiscreteParameter (RealBlock.induced d)
local notation "b" => (Complex.re (ComplexCharacterData.exponent d) + ((0 : ℕ) : ℝ)/2)

private theorem raisedLine (δ' X : Block ℝ 2)
    (hδ' : δ'.IsIrreducibleAdmissible) (hp' : IsRealLanglandsParameter δ' [.induced (raisedData d m)])
    (hu' : IsRealUnitaryDiscreteBlock (.induced (raisedData d m)))
    (hX : IsSegmentQuotient X δ' 0 (by decide) (Nat.mul_two 1) (-((0 : ℕ) : ℝ)/2)) :
    ∃ (Q : VoganThetaParabolic (glReal 2))
      (hQ : ∀ Y, Y ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ Y).BlockTriangular (OrderDual.toDual ∘ e))
      (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (D : ModuleRep.{0,0,0} Q.parabolicPair),
      PositiveLine 0 m d X Q hQ α D Q.degree ∧
      ∀ Y x, D.lieAction Y x = realFlagTrace B c σ hσ Y.val • x := by
  obtain ⟨Q,D,hQ,hP,hl,_,ha⟩ := positiveFlag 0 m d
  have hd : positiveDiagonal 0 0 (raisedData d m) = c := by
    funext i
    fin_cases i <;> simp [positiveDiagonal,raisedData] <;> ring
  refine ⟨Q,hQ,realFlagLeviCharacter B c σ hσ e Q hP (same_grade 0),D,
    ⟨hP,realFlagLeviCharacter_diagonal B c σ hσ e Q hP (same_grade 0) hQ,hl,?_,?_⟩,ha⟩
  · intro Y x
    rw [realFlagLeviCharacter_projection,ha]
  · apply singletonInduction δ' X _ hδ' hp' hu' hX Q D hQ hP hl
    rwa [hd]

/-- For a unitary size-two discrete parameter, a length-one quotient is a
fixed block and is recovered by exterior translation from every raised weight. -/
def ProjectedTranslation (δ J : Block ℝ 2) (d : ComplexCharacterData) (s : ℂ) (m : ℕ) : Prop :=
  δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.induced d] →
  IsRealUnitaryDiscreteBlock (.induced d) →
  IsSegmentQuotient J δ 0 (by decide) (Nat.mul_two 1) (-((0 : ℕ) : ℝ)/2) →
  RealDiagonalFixedBlock J 0 s (.induced d) ∧
  ∃ (δ' X : Block ℝ 2), δ'.IsIrreducibleAdmissible ∧
    IsDiscreteSeriesBlock realParameterSystem δ' (realDiscreteParameter (.induced d) + m) ∧
    IsSegmentQuotient X δ' 0 (by decide) (Nat.mul_two 1) (-((0 : ℕ) : ℝ)/2) ∧
    RealProjectedRaisedBlock X J 0 m s (.induced d)

theorem projectedTranslation : ProjectedTranslation δ J d s m := by
  intro hδ hp hu hJ
  have ht := ((realDiscreteParameter_rank hp hu).resolve_left (by simp)).2.le
  constructor
  · obtain ⟨Q,D,hQ,hP,hl,_,ha⟩ := positiveFlag 0 0 d
    let α := realFlagLeviCharacter B (positiveDiagonal 0 0 d) σ hσ e Q hP (same_grade 0)
    apply positiveFixed 0 d J Q hQ α D Q.degree s ht
    refine ⟨hP,realFlagLeviCharacter_diagonal _ _ _ _ _ _ _ (same_grade 0) hQ,hl,?_,
      singletonInduction δ J d hδ hp hu hJ Q D hQ hP hl ha⟩
    intro Y x
    unfold α
    rw [realFlagLeviCharacter_projection,ha]
  · obtain ⟨hu',_,δ',X,hδ',hp',ht',hX⟩ := realRaisedSegmentExistence 0 m d hu
    obtain ⟨Q,hQ,α,D,hD,ha⟩ := raisedLine d m δ' X hδ' hp' hu' hX
    obtain ⟨h₀,h₁⟩ := positive_re 0 m d
    refine ⟨δ',X,hδ',ht',hX,rfl,frame 1,_,realPositiveSegmentStrings 0 s m d,?_,
      fun C p => positiveBounds 0 m d X Q hQ α D Q.degree s hD C m p⟩
    obtain ⟨hP,hα,hl,hact,hcoh⟩ := hD
    have hdata := singleQuotientData (Nat.succ_pos 0) m b t c Q hQ α ht h₀ h₁ hP hα
    obtain ⟨⟨f⟩,hf⟩ := realSegmentBottomScalar (m := m) e σ hσ Q hQ S T
      (mergedComplexLeviGrade_reversed 1) hP (disjoint (Nat.succ_pos 0)).symm
      hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2.1
    apply realSingleSegmentQuotient (Nat.succ_pos 0) m b t c Q hQ α hP D Q.degree
      (realBlockPairModule J) (realBlockPairModule X) ht h₀ h₁ hα hl hact hcoh
    apply singletonInduction δ J d hδ hp hu hJ Q _ hQ hP
    · obtain ⟨l⟩ := hl
      exact ⟨(TensorProduct.congr l f).trans (TensorProduct.lid ℂ ℂ)⟩
    · intro Y v
      rw [← positive_cancel_trace 0 m d]
      exact tensor_scalar D _ Y _ _ (ha Y) (hf Y) v

#check ProjectedTranslation
end Singleton
end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
