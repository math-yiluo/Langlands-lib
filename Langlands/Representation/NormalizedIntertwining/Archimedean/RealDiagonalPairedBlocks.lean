import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalSingleStrings

/-! # Paired block estimates from induction of lines -/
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
open private singleData from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentTranslation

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
local notation "t" => realDiscreteParameter (RealBlock.induced d)
local notation "b" => (Complex.re (ComplexCharacterData.exponent d) + (k : ℝ)/2)
variable (X H : Block ℝ ((k+1)+(k+1))) (Q : VoganThetaParabolic (glReal ((k+1)+(k+1))))
  (hQ : ∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix (mergedComplexLeviPairing (k+1))
    (mergedComplexLeviPairing_involutive (k+1)) A).BlockTriangular
      (OrderDual.toDual ∘ mergedComplexLeviGrade (k+1)))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
local notation "δ" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "F" => realSegmentExtremalCoefficient (m := m) σ hσ e (mergedComplexLeviGrade_reversed r)
  Q hQ S T (disjoint hr) (grade_order hr)

/-- Realization of the block at discrete parameter increased by `m` as the
cohomological induction of the line with the specified two diagonal entries. -/
def RealPairedSegmentLine : Prop :=
  (∀ A : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection A)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ A.val)) ∧
  (∀ i, α (Q.projection (δ (Pi.single i 1))) = c (blockIndex B i)) ∧
  Nonempty (D.Space ≃ₗ[ℂ] ℂ) ∧ (∀ A x, D.lieAction A x = α (Q.projection A) • x) ∧
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D (realBlockPairModule X)

private theorem diagonal_re : (c 0).re = b-t-m+1/2 ∧ (c 1).re = b+t+m-(r : ℕ)+1/2 := by
  simp [segmentDiagonal,realDiscreteParameter,Complex.div_ofNat_re]

variable (s : ℂ)
private theorem head_re : (realSegmentComplexHead k s (.induced d)).re = b+s.re := by
  simp [realSegmentComplexHead,Complex.div_ofNat_re]
  ring

private theorem bounds (h : RealPairedSegmentLine k m d X Q hQ α D j)
    (C : ModuleRep.{0,0,0} (glReal (r+r)).harishChandraPair) (l : ℕ) (p : ℕ × ℕ)
    (hb : RealDiagonalWeightBasis σ hσ C l p) :
    RealDiagonalTensorSpectrum X s C r l (realSegmentComplexHead k s (.induced d)).re (t+m) p 0 := by
  obtain ⟨hP,ha,hl,hD,hX⟩ := h
  obtain ⟨h₀,h₁⟩ := diagonal_re k m d
  rw [head_re]
  exact realDiagonalPairedSpectrum hr s l p b (t+m) c Q hQ α D j X C
    (by rw [h₀]; ring) (by rw [h₁]; ring) hP ha hl hD hX hb

/-- A single line realization at the original parameter gives the fixed
block conditions for every twist. -/
theorem realDiagonalFixedPaired (ht : 0 ≤ t) (h : RealPairedSegmentLine k 0 d X Q hQ α D j) :
    RealDiagonalFixedBlock X k s (.induced d) := by
  obtain ⟨h₀,h₁⟩ := diagonal_re k 0 d
  obtain ⟨hP,ha,hl,hD,hX⟩ := h
  have hdata := singleData hr 0 b t (segmentDiagonal k 0 d) Q hQ α ht h₀ h₁ hP ha
  have hχ := realDiagonalLineCharacter σ hσ X e Q hQ B α (segmentDiagonal k 0 d) D j hP
    hdata.2.2.1 hdata.2.2.2.1 ha hl hD hX
  refine ⟨frame r,_,realDiagonalSingleStrings_zero k s d,?_,?_⟩
  · intro z y
    rw [hχ z,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply]
    rfl
  · intro C l p hb
    have hspec := bounds k 0 d X Q hQ α D j s ⟨hP,ha,hl,hD,hX⟩ C l p hb
    rw [Nat.cast_zero,add_zero] at hspec
    exact hspec

/-- The paired line and its extremal twist give the raised block conditions
for every twist of the inducing parameter. -/
def RealDiagonalRaisedPairedStatement : Prop :=
  0 ≤ t → RealPairedSegmentLine k m d X Q hQ α D j →
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j
    (D.tensorProduct F (fun _ _ h => Q.intermediateTangent_one h)) (realBlockPairModule H) →
  RealDiagonalRaisedBlock X H k m s (.induced d)

theorem realDiagonalRaisedPaired : RealDiagonalRaisedPairedStatement k m d X H Q hQ α D j s := by
  intro ht h hH
  obtain ⟨h₀,h₁⟩ := diagonal_re k m d
  obtain ⟨hP,ha,hl,hD,hX⟩ := h
  refine ⟨rfl,Or.inr ⟨hr,rfl,?_⟩,frame r,_,realDiagonalSingleStrings k s m d,?_,?_⟩
  · exact ⟨b,t,c,Q,hQ,α,D,j,ht,h₀,h₁,hP,ha,hl,hD,hX,hH⟩
  · exact realSingleSegmentTranslation hr m b t c Q hQ α D j (realBlockPairModule H)
      (realBlockPairModule X) ht h₀ h₁ hP ha hl hD hX hH
  · exact fun C p => bounds k m d X Q hQ α D j s ⟨hP,ha,hl,hD,hX⟩ C m p

#check RealPairedSegmentLine
#check RealDiagonalRaisedPairedStatement
end SingleTranslation
end Langlands.NormalizedIntertwining.Archimedean
