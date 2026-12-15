import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentHead
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPositiveSegmentReduction

/-! # Simple quotient criterion with the positive weight in the first half -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open Langlands.Algebra Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open VoganThetaParabolic JacquetTranslation
attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.LocalFactor.Archimedean
open Langlands.Classification.SegmentProductCuspidalEmbedding
namespace SingleTranslation
open private identify transport from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentHead

variable (k : ℕ) (d : ComplexCharacterData)
local notation "r" => (k+1)
local notation "hr" => Nat.succ_pos k
local notation "B" => shape hr
local notation "c" => positiveDiagonal k 0 d
local notation "e" => mergedComplexLeviGrade r
local notation "σ" => mergedComplexLeviPairing r
local notation "hσ" => mergedComplexLeviPairing_involutive r
variable (Q : VoganThetaParabolic (glReal ((k+1)+(k+1))))
  (W : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)

/-- The cohomological induction exists and has the parameter given by the two
entries of the twisted differential minus the ambient half sum. -/
def RealPositiveSegmentCohomology : Prop :=
  (∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ A).BlockTriangular (OrderDual.toDual ∘ e)) →
  (∀ A : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection A)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ A.val)) →
  Nonempty (W.Space ≃ₗ[ℂ] ℂ) → (∀ A x, W.lieAction A x = realFlagTrace B c σ hσ A.val • x) →
  ∃ X : ModuleRep.{0,0,0} (glReal (r+r)).harishChandraPair,
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j W X ∧
    HasSpecifiedInfinitesimalCharacter (glReal (r+r)) X.lieAction
      (realPairedNormalizedCharacter σ hσ (fun i => c (blockIndex B i) - rho (r+r) i))

theorem realPositiveSegmentCohomology : RealPositiveSegmentCohomology k d Q W j := by
  let u := characterOfParams (-d.weight) d.exponent
  have heq : segmentDiagonal k 0 u = positiveDiagonal k 0 d := by
    funext i
    fin_cases i <;> simp [segmentDiagonal, positiveDiagonal, u] <;> ring
  have h := realSingleSegmentCohomology k u Q W j
  unfold RealSingleSegmentCohomology at h
  rwa [heq] at h

variable (δ : Block ℝ 2)
/-- The required irreducibility and nonzero map for cohomology in the middle
compact degree. The source of the map is the descending induction. -/
def RealPositiveSegmentHead : Prop :=
  δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.induced d] →
  IsRealUnitaryDiscreteBlock (.induced d) →
  ∀ (Q : VoganThetaParabolic (glReal (r+r))) (W : ModuleRep.{0,0,0} Q.parabolicPair),
    (∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ A).BlockTriangular (OrderDual.toDual ∘ e)) →
    (∀ A : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection A)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ A.val)) →
    Nonempty (W.Space ≃ₗ[ℂ] ℂ) → (∀ A x, W.lieAction A x = realFlagTrace B c σ hσ A.val • x) →
    ∀ X : ModuleRep.{0,0,0} (glReal (r+r)).harishChandraPair,
      IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap Q.degree W X →
      HasSpecifiedInfinitesimalCharacter (glReal (r+r)) X.lieAction
        (realPairedNormalizedCharacter σ hσ (fun i => c (blockIndex B i) - rho (r+r) i)) →
      IsIrreducibleGKModule X.groupAction X.lieAction ∧
      ∃ f : (descending k δ).Space →ₗ[ℂ] X.Space, (descending k δ).Intertwines X f ∧ f ≠ 0

/-- The simple quotient criterion suffices for the diagram at the point. -/
def RealPositiveSegmentHeadReduction : Prop :=
  (∀ k d δ, RealPositiveSegmentHead k d δ) → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realPositiveSegmentInduction_of_head (h : ∀ k d δ, RealPositiveSegmentHead k d δ) :
    RealPositiveSegmentInduction := by
  intro l τ J u hτ hp hu hJ
  dsimp only
  intro F D hF hP hl ha
  obtain ⟨X,hX,hχ⟩ := realPositiveSegmentCohomology l u F D F.degree hF hP hl ha
  obtain ⟨hi,f,hf,hn⟩ := h l u τ hτ hp hu F D hF hP hl ha X hX hχ
  have hd : ∃ t, IsDiscreteSeriesBlock realParameterSystem τ t :=
    ⟨_,RealBlock.induced u,hp,hu,rfl⟩
  obtain ⟨t,ht,hb⟩ := identify l τ J hτ hd hJ X hi f hf hn
  exact transport (Y := realBlockPairModule J) F D hX t ht hb

theorem realPositiveSegmentHeadReduction : RealPositiveSegmentHeadReduction :=
  fun h => realPositiveSegmentReduction (realPositiveSegmentInduction_of_head h)

end SingleTranslation
end Langlands.NormalizedIntertwining.Archimedean
