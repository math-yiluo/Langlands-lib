import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentInduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentSpectrum
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealProjectedShiftReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentBottomScalar

/-! # The point diagram from positive-first single-segment induction -/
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
open private mem_half from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentTranslation
open private same_grade tensor_scalar from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentInduction
open private singleQuotientData from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentQuotient

/-- Identification of one centered segment quotient by the two-block flag and
its inducing differential. The coefficient includes the determinant twist. -/
def RealPositiveSegmentInduction : Prop :=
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
      (∀ A x, D.lieAction A x = realFlagTrace (shape (Nat.succ_pos k)) (positiveDiagonal k 0 d)
        (mergedComplexLeviPairing (k+1)) (mergedComplexLeviPairing_involutive (k+1)) A.val • x) →
      IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap Q.degree D (realBlockPairModule J)

section
variable (k m : ℕ) (d : ComplexCharacterData)
local notation "r" => (k+1)
local notation "hr" => Nat.succ_pos k
local notation "B" => shape hr
local notation "S" => half hr 1
local notation "T" => half hr 0
local notation "c" => positiveDiagonal k m d
local notation "e" => mergedComplexLeviGrade r
local notation "σ" => mergedComplexLeviPairing r
local notation "hσ" => mergedComplexLeviPairing_involutive r
local notation "t" => realDiscreteParameter (RealBlock.induced d)
local notation "b" => (Complex.re (ComplexCharacterData.exponent d) + (k : ℝ)/2)
variable (X : Block ℝ ((k+1)+(k+1))) (Q : VoganThetaParabolic (glReal ((k+1)+(k+1))))
  (hQ : ∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix (mergedComplexLeviPairing (k+1))
    (mergedComplexLeviPairing_involutive (k+1)) A).BlockTriangular
      (OrderDual.toDual ∘ mergedComplexLeviGrade (k+1)))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ)
local notation "diagElem" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ

/-- Realization of the block at discrete parameter increased by `m` as the
cohomological induction of the line with the specified two diagonal entries. -/
private def PositiveLine : Prop :=
  (∀ A : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection A)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ A.val)) ∧
  (∀ i, α (Q.projection (diagElem (Pi.single i 1))) = c (blockIndex B i)) ∧
  Nonempty (D.Space ≃ₗ[ℂ] ℂ) ∧ (∀ A x, D.lieAction A x = α (Q.projection A) • x) ∧
  IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D (realBlockPairModule X)

private theorem positive_re : (c 0).re = b+t+m+1/2 ∧ (c 1).re = b-t-m-(r : ℕ)+1/2 := by
  simp [positiveDiagonal,realDiscreteParameter,Complex.div_ofNat_re]

variable (s : ℂ)
private theorem positive_head_re : (realSegmentComplexHead k s (.induced d)).re = b+s.re := by
  simp [realSegmentComplexHead,Complex.div_ofNat_re]
  ring

private theorem positiveBounds (h : PositiveLine k m d X Q hQ α D j)
    (C : ModuleRep.{0,0,0} (glReal (r+r)).harishChandraPair) (l : ℕ) (p : ℕ × ℕ)
    (hb : RealDiagonalWeightBasis σ hσ C l p) :
    RealDiagonalTensorSpectrum X s C r l (realSegmentComplexHead k s (.induced d)).re (t+m) p 0 := by
  obtain ⟨hP,ha,hl,hD,hX⟩ := h
  obtain ⟨h₀,h₁⟩ := positive_re k m d
  rw [positive_head_re]
  exact realSingleSegmentSpectrum hr s l p b (t+m) c Q hQ α D j X C
    (by rw [h₀]; ring) (by rw [h₁]; ring) hP ha hl hD hX hb

/-- A single line realization at the original parameter gives the fixed
block conditions for every twist. -/
private theorem positiveFixed (ht : 0 ≤ t) (h : PositiveLine k 0 d X Q hQ α D j) :
    RealDiagonalFixedBlock X k s (.induced d) := by
  obtain ⟨h₀,h₁⟩ := positive_re k 0 d
  obtain ⟨hP,ha,hl,hD,hX⟩ := h
  have hdata := singleQuotientData hr 0 b t (positiveDiagonal k 0 d) Q hQ α ht h₀ h₁ hP ha
  have hχ := realDiagonalLineCharacter σ hσ X e Q hQ B α (positiveDiagonal k 0 d) D j hP
    hdata.2.2.1 hdata.2.2.2.1 ha hl hD hX
  refine ⟨frame r,_,realPositiveSegmentStrings_zero k s d,?_,?_⟩
  · intro z y
    rw [hχ z,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply]
    rfl
  · intro C l p hb
    have hspec := positiveBounds k 0 d X Q hQ α D j s ⟨hP,ha,hl,hD,hX⟩ C l p hb
    rw [Nat.cast_zero,add_zero] at hspec
    exact hspec

private theorem positive_cancel_trace (X : (glReal (r+r)).complexLieAlgebra) :
    realFlagTrace B c σ hσ X + realSegmentExtremalLieScalar (m := m) σ hσ S T X =
      realFlagTrace B (positiveDiagonal k 0 d) σ hσ X := by
  have hh (a : Fin 2) : (half hr a).val = Finset.univ.filter (fun i => blockIndex B i = a) := by
    ext i
    simp [mem_half]
  unfold realFlagTrace realSegmentExtremalLieScalar
  rw [hh, hh, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize blockIndex B i = a
  fin_cases a <;> simp [positiveDiagonal] <;> ring

theorem positiveFlag : RealFlagLine B c (powers r 0 (-(d.weight + 2 * m))) σ hσ e := by
  let u := -(realDiscreteParameter (.induced d) + (m : ℝ))
  have h := flagLine hr 0 (d.exponent + k/2) u (-(d.weight + 2 * m))
    (by simp [u,realDiscreteParameter]; ring)
  have heq : diagonal r 0 (d.exponent + k/2) u = c := by
    funext i
    fin_cases i <;> simp [diagonal, u, realDiscreteParameter, positiveDiagonal] <;> ring
  rwa [heq] at h

private theorem positiveSegmentLine (h : RealPositiveSegmentInduction)
    (δ : Block ℝ 2) (J : Block ℝ (r+r)) (d' : ComplexCharacterData)
    (hδ : δ.IsIrreducibleAdmissible) (hp : IsRealLanglandsParameter δ [.induced d'])
    (hu : IsRealUnitaryDiscreteBlock (.induced d'))
    (hJ : IsSegmentQuotient J δ k (by decide) (Nat.mul_two _) (-(k : ℝ)/2))
    (hd : positiveDiagonal k 0 d' = c) :
    ∃ (Q : VoganThetaParabolic (glReal (r+r)))
      (hQ : ∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ A).BlockTriangular (OrderDual.toDual ∘ e))
      (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (D : ModuleRep.{0,0,0} Q.parabolicPair),
      PositiveLine k m d J Q hQ α D Q.degree ∧
      ∀ A x, D.lieAction A x = realFlagTrace B c σ hσ A.val • x := by
  obtain ⟨Q,D,hQ,hP,hl,_,ha⟩ := positiveFlag k m d
  refine ⟨Q,hQ,realFlagLeviCharacter B c σ hσ e Q hP (same_grade k),D,
    ⟨hP,realFlagLeviCharacter_diagonal B c σ hσ e Q hP (same_grade k) hQ,hl,?_,?_⟩,ha⟩
  · intro A x
    rw [realFlagLeviCharacter_projection,ha]
  · apply h k δ J d' hδ hp hu hJ Q D hQ hP hl
    rwa [hd]

private theorem positiveRaised (h : RealPositiveSegmentInduction)
    (δ₀ : Block ℝ 2) (J : Block ℝ (r+r)) (hδ : δ₀.IsIrreducibleAdmissible)
    (hp : IsRealLanglandsParameter δ₀ [.induced d]) (hu : IsRealUnitaryDiscreteBlock (.induced d))
    (hJ : IsSegmentQuotient J δ₀ k (by decide) (Nat.mul_two _) (-(k : ℝ)/2)) (ht : 0 < t) :
    ∃ (δ' : Block ℝ 2) (A : Block ℝ (r+r)), δ'.IsIrreducibleAdmissible ∧
      IsDiscreteSeriesBlock realParameterSystem δ' (t + m) ∧
      IsSegmentQuotient A δ' k (by decide) (Nat.mul_two _) (-(k : ℝ)/2) ∧
      RealProjectedRaisedBlock A J k m s (.induced d) := by
  obtain ⟨hu',_,δ',A,hδ',hp',ht',hA⟩ := realRaisedSegmentExistence k m d hu
  have hd : positiveDiagonal k 0 (raisedData d m) = c := by
    funext i
    fin_cases i <;> simp [positiveDiagonal, raisedData] <;> ring
  obtain ⟨Q,hQ,α,D,hD,ha⟩ := positiveSegmentLine k m d h δ' A (raisedData d m) hδ' hp' hu' hA hd
  obtain ⟨h₀,h₁⟩ := positive_re k m d
  refine ⟨δ',A,hδ',ht',hA,rfl,frame r,_,realPositiveSegmentStrings k s m d,?_,
    fun C p => positiveBounds k m d A Q hQ α D Q.degree s hD C m p⟩
  obtain ⟨hP,hα,hl,hact,hX⟩ := hD
  have hdata := singleQuotientData hr m b t c Q hQ α ht.le h₀ h₁ hP hα
  obtain ⟨⟨f⟩,hf⟩ := realSegmentBottomScalar (m := m) e σ hσ Q hQ S T
    (mergedComplexLeviGrade_reversed r) hP (disjoint hr).symm hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2.1
  apply realSingleSegmentQuotient hr m b t c Q hQ α hP D Q.degree (realBlockPairModule J)
    (realBlockPairModule A) ht.le h₀ h₁ hα hl hact hX
  apply h k δ₀ J d hδ hp hu hJ Q _ hQ hP
  · obtain ⟨l⟩ := hl
    exact ⟨(TensorProduct.congr l f).trans (TensorProduct.lid ℂ ℂ)⟩
  · intro Y v
    rw [← positive_cancel_trace k m d]
    exact tensor_scalar D _ Y _ _ (ha Y) (hf Y) v
end

section Individual
variable {n N : ℕ} (k : ℕ) (δ : Block ℝ (n+1)) (J : Block ℝ N) (s : ℂ) (d : RealBlock)
   (h : (k+1)*(n+1) = N) (hδ : δ.IsIrreducibleAdmissible) (hd : IsRealLanglandsParameter δ [d])
   (hu : IsRealUnitaryDiscreteBlock d) (hJ : IsSegmentQuotient J δ k (Nat.succ_pos n) h (-(k : ℝ)/2))
include hδ hd hu hJ
private theorem positiveFixedBlock (hp : RealPositiveSegmentInduction) :
    RealDiagonalFixedBlock J k s d := by
  have hR := (RealCartanBlockLayout.realRank_singleton d).symm.trans hd.1
  have ht := realDiscreteParameter_rank hd hu
  cases d with
  | character a =>
    change 1 = n + 1 at hR
    obtain rfl : n = 0 := by omega
    obtain rfl : N = k+1 := h.symm.trans (Nat.mul_one _)
    obtain ⟨hl,ha⟩ := realCharacterSegmentLine k δ J a hδ hd hu hJ
    exact realDiagonalFixedCharacter k s a J hl ha
  | induced a =>
    change 2 = n + 1 at hR
    obtain rfl : n = 1 := by omega
    obtain rfl : N = (k+1)+(k+1) := h.symm.trans (Nat.mul_two _)
    obtain ⟨Q,hQ,α,D,hL,_⟩ := positiveSegmentLine k 0 a hp δ J a hδ hd hu hJ rfl
    exact positiveFixed k a J Q hQ α D Q.degree s ((ht.resolve_left (by simp)).2.le) hL

private theorem positiveRaisedBlock (hp : RealPositiveSegmentInduction) (ht : 0 < realDiscreteParameter d) (l : ℕ) :
    ∃ (m : ℕ) (δ' : Block ℝ (n+1)) (X : Block ℝ N), l ≤ m ∧ δ'.IsIrreducibleAdmissible ∧
      IsDiscreteSeriesBlock realParameterSystem δ' (realDiscreteParameter d + m) ∧
      IsSegmentQuotient X δ' k (Nat.succ_pos n) h (-(k : ℝ)/2) ∧ RealProjectedRaisedBlock X J k m s d := by
  obtain rfl : n = 1 := ((realDiscreteParameter_rank hd hu).resolve_left fun e => ht.ne' e.2).1
  obtain rfl : N = (k+1)+(k+1) := h.symm.trans (Nat.mul_two _)
  cases d with
  | character a => exact (lt_irrefl _ ht).elim
  | induced a =>
    obtain ⟨δ',X,hδ',ht',hX,hproj⟩ := positiveRaised k l a s hp δ J hδ hd hu hJ ht
    exact ⟨l,δ',X,le_rfl,hδ',ht',hX,hproj⟩
end Individual

/-- The induction identification for individual centered segments suffices for both point assertions. -/
def RealPositiveSegmentReductionStatement : Prop :=
  RealPositiveSegmentInduction → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realPositiveSegmentReduction : RealPositiveSegmentReductionStatement := by
  intro hp
  apply realProjectedShiftReduction
  intro n k δ J x d hδ hd hu hJ _ _ _ g _ _ i j hij _ ht hu' hut hb
  obtain ⟨m,δ₀,X,hm,h₀,hz,hX,hp'⟩ := positiveRaisedBlock (k i) (δ i) (J i) (x i) (d i) rfl
    (hδ i) (hd i) (hu i) (hJ i) hp ht (k 0)
  have hq := positiveFixedBlock (k j) (δ j) (J j) (x j) (d j) rfl (hδ j) (hd j) (hu j) (hJ j) hp
  let δ' := Function.update δ i δ₀
  let π : Blocks ℝ (segmentBlockShape n k) := Function.update J i X
  have he : π j = J j := Function.update_of_ne hij.symm _ _
  have hi : π i = X := Function.update_self _ _ _
  rw [← hi] at hp'
  refine ⟨m,δ',π,hm,?_,?_,he,hp',hq⟩
  · intro a
    by_cases ha : a = i
    · subst a
      rw [realRaisedParameter,ite_eq_left rfl,show δ' i = δ₀ from Function.update_self _ _ _]
      exact ⟨h₀,hz⟩
    · rw [realRaisedParameter,ite_eq_right ha,Nat.cast_zero,add_zero,show δ' a = δ a from Function.update_of_ne ha _ _]
      exact ⟨hδ a,d a,hd a,hu a,rfl⟩
  · intro a
    by_cases ha : a = i
    · subst a
      rw [hi,show δ' i = δ₀ from Function.update_self _ _ _]
      exact hX
    · rw [show π a = J a from Function.update_of_ne ha _ _,show δ' a = δ a from Function.update_of_ne ha _ _]
      exact hJ a

end SingleTranslation
end Langlands.NormalizedIntertwining.Archimedean
