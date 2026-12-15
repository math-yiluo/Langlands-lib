import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPositiveSegmentHead
import Langlands.Representation.RealReductive.Vogan.CoinductionTwoLadders
import Langlands.Representation.RealReductive.Vogan.BlockRealCohomologicalDegree
import Langlands.Representation.RealReductive.PairCompatibleProof

/-! # The positive real singleton and its two strings of compact weights -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open Langlands.Algebra Langlands.Automorphic.ComplexPlaceParameter
open VoganThetaParabolic JacquetTranslation
attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.LocalFactor.Archimedean
open private blockRealUpperLie blockReal_mem_normalizer blockReal_levi_mem_iff_commute from Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic

namespace Singleton
local notation "R" => glReal 2
local notation "L" => RealReductiveGroup.complexLieAlgebra (glReal 2)
local notation "K" => RealReductiveGroup.maximalCompact (glReal 2)
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "σ" => mergedComplexLeviPairing 1
local notation "hσ" => mergedComplexLeviPairing_involutive 1
local notation "e" => mergedComplexLeviGrade 1
local notation "A" => glRealPairedLieMatrix σ hσ
local notation "D" => (!![1,0;0,-1] : M)
local notation "H" => LieEquiv.symm (A) D
local notation "E" => LieEquiv.symm (A) (!![0,1;0,0] : M)
local notation "F" => LieEquiv.symm (A) (!![0,0;1,0] : M)
local notation "Z" => LieEquiv.symm (A) (1 : M)
private theorem swap0 : σ 0 = 1 := by decide
private theorem swap1 : σ 1 = 0 := by decide
private theorem grade0 : e 0 = 1 := by decide
private theorem grade1 : e 1 = -1 := by decide

private theorem compactH : H ∈ (R).kAlgebra := by
  apply (R).mem_kAlgebra_iff_complexLieCartan.mpr
  apply (show Function.Injective (A) from (A).injective)
  rw [show (R).complexLieCartan H = (R).lieCartan.baseChange ℂ H from rfl,
    glRealPairedLieMatrix_cartan,LieEquiv.apply_symm_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockReversalCartan,swap0,swap1]

local notation "ad" => RealReductiveGroup.pairAdjoint (glReal 2)
local notation "U" => glRealPairedMatrixUnit σ hσ
private theorem adj (k : K) (X : L) :
    A (ad k X) = (U k : M) * A X * (↑((U k)⁻¹) : M) := by
  rw [VoganThetaParabolic.pairAdjoint_eq_complexAdjoint,glRealPairedLieMatrix_adjoint]

private theorem sign (k : K) : ad k H = H ∨ ad k H = -H := by
  let B := A (ad k H)
  have hc := (R).mem_kAlgebra_iff_complexLieCartan.mp ((R).pairAdjoint_mem_kAlgebra k compactH)
  change (R).lieCartan.baseChange ℂ (ad k H) = _ at hc
  have ht : blockReversalCartan σ B = B := (glRealPairedLieMatrix_cartan σ hσ _).symm.trans (congrArg (A) hc)
  have hs : B * B = 1 := by
    have hd : D * D = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    unfold B
    rw [adj,LieEquiv.apply_symm_apply,mul_assoc,← mul_assoc (↑((U k)⁻¹) : M),
      ← mul_assoc (↑((U k)⁻¹) : M),Units.inv_mul,one_mul,mul_assoc,← mul_assoc D,hd,one_mul,Units.mul_inv]
  have ht' (i j) := congrArg (fun C : M => C i j) ht
  have hx := ht' 0 1
  have hy := ht' 1 0
  have hz := ht' 1 1
  simp only [blockReversalCartan,Matrix.of_apply,swap0,swap1] at hx hy hz
  have h01 : B 0 1 = 0 := by linear_combination -(1/2 : ℂ) * hx
  have h10 : B 1 0 = 0 := by linear_combination -(1/2 : ℂ) * hy
  have h00 := congrArg (fun C : M => C 0 0) hs
  simp [Matrix.mul_apply,Fin.sum_univ_two,h01] at h00
  rcases mul_self_eq_one_iff.mp h00 with h|h
  · left; apply (show Function.Injective (A) from (A).injective)
    rw [LieEquiv.apply_symm_apply]
    change B = D
    ext i j; fin_cases i <;> fin_cases j <;> simp [h,h01,h10,← hz]
  · right; apply (show Function.Injective (A) from (A).injective)
    rw [map_neg,LieEquiv.apply_symm_apply]
    change B = -D
    ext i j; fin_cases i <;> fin_cases j <;> simp [h,h01,h10,← hz]

private def reflection : K := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
  have hp : P * P = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨⟨P,P,hp,hp⟩,?_⟩
  rw [(R).mem_maximalCompact_iff_dagger_mul_self,glReal.toUnits_apply,glReal.dagger_apply]
  change P.transpose * P = 1
  rw [show P.transpose = P by ext i j; fin_cases i <;> fin_cases j <;> rfl,hp]

private theorem reflected : ad reflection H = -H := by
  let P : M := !![0,1;1,0]
  let B := blockPairedBasisUnit σ hσ
  have hu : (U reflection : M) = P := by
    rw [glRealPairedMatrixUnit_val]
    have hb : (B : M) = blockPairedBasis σ := rfl
    have hm : ((reflection.val : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) = P := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [reflection,P]
    have hp : (σ).permMatrix ℂ = P := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P,Equiv.Perm.permMatrix,swap0,swap1]
    have hc : P * (B : M) = (B : M) * P := by
      rw [hb,blockPairedBasis,hp]
      simp [mul_add,add_mul]
    rw [hm,mul_assoc,hc,← mul_assoc,Units.inv_mul,one_mul]
  apply (show Function.Injective (A) from (A).injective)
  rw [adj,map_neg,LieEquiv.apply_symm_apply]
  have h : (U reflection : M) * D = -D * (U reflection : M) := by
    rw [hu]; ext i j; fin_cases i <;> fin_cases j <;> simp [P,Matrix.mul_apply,Fin.sum_univ_two]
  rw [h,mul_assoc,Units.mul_inv,mul_one]

private theorem bracket : ⁅F,H⁆ = (2 : ℂ) • F ∧ ⁅F,E⁆ = -H ∧ ⁅F,Z⁆ = 0 := by
  refine ⟨?_,?_,?_⟩ <;> apply (show Function.Injective (A) from (A).injective) <;>
    rw [LieEquiv.map_lie] <;> simp only [map_smul,map_neg,map_zero,LieEquiv.apply_symm_apply,
      LieRing.of_associative_ring_bracket] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two]

private theorem spanning (Y : L) : ∃ p q r t : ℂ, Y = p • H + q • E + r • F + t • Z := by
  refine ⟨(A Y 0 0 - A Y 1 1)/2,A Y 0 1,A Y 1 0,(A Y 0 0 + A Y 1 1)/2,?_⟩
  apply (show Function.Injective (A) from (A).injective)
  simp only [map_add,map_smul,LieEquiv.apply_symm_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

variable (Q : VoganThetaParabolic R)
  (hq : ∀ Y, Y ∈ Q.lie ↔ (A Y).BlockTriangular (OrderDual.toDual ∘ e))
include hq in
private theorem fixes (k : K) : k.val ∈ (R).complexLieNormalizer Q.lie ↔ ad k H = H := by
  have h : Q.lie = blockRealUpperLie σ hσ e := by ext Y; exact hq Y
  have hD : Matrix.diagonal (fun i => (e i : ℂ)) = D := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [grade0,grade1]
  rw [h,blockReal_mem_normalizer σ hσ e (mergedComplexLeviGrade_reversed 1),
    blockReal_levi_mem_iff_commute,hD,← (show Function.Injective (A) from (A).injective).eq_iff,
    adj,LieEquiv.apply_symm_apply]
  constructor
  · intro h'
    rw [h'.eq,mul_assoc,Units.mul_inv,mul_one]
  · intro h'
    change (U k : M) * D = D * (U k : M)
    have t := congrArg (fun C : M => C * (U k : M)) h'
    simpa only [mul_assoc,Units.inv_mul,mul_one] using t

include hq in
private theorem cosets (k : K) : ∃ g, k = Q.levi.compactInclusion g ∨
    k = Q.levi.compactInclusion g * reflection := by
  have lift (l : K) (hl : ad l H = H) : ∃ g, l = Q.levi.compactInclusion g := by
    let g : (R).complexLieNormalizer Q.lie := ⟨l.val,(fixes Q hq l).mpr hl⟩
    exact ⟨⟨g,(Q.levi.mem_maximalCompact g).mpr l.prop⟩,rfl⟩
  rcases sign k with h|h
  · obtain ⟨g,hg⟩ := lift k h
    exact ⟨g,Or.inl hg⟩
  · have hs : ad reflection⁻¹ H = -H := by
      have h' := congrArg (ad reflection⁻¹) reflected
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_neg] at h'
      simpa only [neg_neg] using (congrArg Neg.neg h').symm
    obtain ⟨g,hg⟩ := lift (k * reflection⁻¹) (by rw [map_mul,Module.End.mul_apply,hs,map_neg,h,neg_neg])
    exact ⟨g,Or.inr (by rw [← hg,inv_mul_cancel_right])⟩

include hq in
private theorem root (g : Q.levi.group.maximalCompact) :
    ∃ r : ℂ, ad (Q.levi.compactInclusion g) F = r • F := by
  let k := Q.levi.compactInclusion g
  have hk : ad k H = H := (fixes Q hq k).mp g.val.prop
  have h := (R).pairAdjoint_lie k F H
  rw [bracket.1,map_smul,hk] at h
  have h' := congrArg (A) h
  rw [map_smul,LieEquiv.map_lie,LieEquiv.apply_symm_apply,LieRing.of_associative_ring_bracket] at h'
  let B := A (ad k F)
  refine ⟨B 1 0,?_⟩
  apply (show Function.Injective (A) from (A).injective)
  rw [map_smul,LieEquiv.apply_symm_apply]
  change B = _
  change (2 : ℂ) • B = B * D - D * B at h'
  ext i j
  have h'' := congrArg (fun C : M => C i j) h'
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at h'' ⊢ <;>
    first | exact h'' | linear_combination (1/2 : ℂ) * h'' | linear_combination (1/4 : ℂ) * h''

variable (d : ComplexCharacterData) (W : ModuleRep.{0,0,0} Q.parabolicPair)
local notation "B₀" => shape (Nat.succ_pos 0)
local notation "tr" => realFlagTrace B₀ (positiveDiagonal 0 0 d) σ hσ
open private index_left index_right from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentTranslation

private theorem evaluate (Y : L) : tr Y = (d.exponent + (d.weight : ℂ)/2 + 1/2) * A Y 0 0 +
    (d.exponent - (d.weight : ℂ)/2 - 1/2) * A Y 1 1 := by
  have h0 : blockIndex B₀ 0 = 0 := by
    have h := blockIndex_index B₀ 0 0
    rw [index_left] at h
    exact h
  have h1 : blockIndex B₀ 1 = 1 := by
    have h := blockIndex_index B₀ 1 0
    rw [index_right] at h
    exact h
  unfold realFlagTrace
  rw [Fin.sum_univ_two,h0,h1]
  simp [positiveDiagonal,-mul_eq_mul_right_iff]; ring

include hq in
private theorem generators : H ∈ Q.lie ∧ E ∈ Q.lie ∧ Z ∈ Q.lie := by
  refine ⟨(hq _).mpr ?_,(hq _).mpr ?_,(hq _).mpr ?_⟩ <;>
    rw [LieEquiv.apply_symm_apply] <;> intro i j hij <;>
    change e i < e j at hij <;> fin_cases i <;> fin_cases j <;> simp [grade0,grade1] at hij ⊢

include hq in
theorem zero_degree (hp : ∀ Y : Q.lie, A (Q.levi.complexInclusion (Q.projection Y)) =
    blockDiagonalPart ℂ e (A Y.val)) : Q.degree = 0 := by
  rw [blockRealCohomologicalDegree 2 σ hσ e (mergedComplexLeviGrade_reversed 1) Q hq hp]
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  rintro ⟨⟨i,j⟩,h⟩
  fin_cases i <;> fin_cases j <;> simp [grade0,grade1,swap0,swap1] at h

variable (X : ModuleRep.{0,0,0} (glReal 2).harishChandraPair)
local notation "ι" => RelativePairHom.comp Q.zuckermanMap Q.coinductionMap

include hq in
theorem irreducible (hm : 0 < d.weight) (b : W.Space ≃ₗ[ℂ] ℂ)
    (ha : ∀ Y x, W.lieAction Y x = tr Y.val • x)
    (c : X.Space →ₗ[ℂ] W.Space) (hc : ModuleRep.IsRightAdjointValue ι W X c)
    (hn : Nontrivial X.Space) : IsIrreducibleGKModule X.groupAction X.lieAction := by
  have h (Y : L) (hY : Y ∈ Q.lie) (x : X.Space) :
      (b.toLinearMap.comp c) (X.lieAction Y x) = tr Y * (b.toLinearMap.comp c) x := by
    have h' := hc.2.2.1 ⟨Y,hY⟩ x
    change c (X.lieAction Y x) = W.lieAction ⟨Y,hY⟩ (c x) at h'
    rw [ha] at h'
    simp only [LinearMap.comp_apply,h',map_smul,smul_eq_mul]
  obtain ⟨hH,hE,hZ⟩ := generators Q hq
  refine TwoLadders.simple ι W X c H E F Z (d.weight.natAbs + 1) (2 * d.exponent) b reflection
    (R).harishChandraPair_isCompatible compactH (Nat.succ_pos _) bracket.1 bracket.2.1 bracket.2.2
    spanning reflected (cosets Q hq) (root Q hq) hc ?_ ?_ ?_ hn
  · intro x
    rw [h H hH,evaluate,LieEquiv.apply_symm_apply]
    have hcast : (d.weight.natAbs : ℂ) = d.weight := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg hm.le]
    simp [hcast,-mul_eq_mul_right_iff]; ring
  · intro x
    rw [h E hE,evaluate,LieEquiv.apply_symm_apply]
    simp
  · intro x
    rw [h Z hZ,evaluate,LieEquiv.apply_symm_apply]
    simp [-mul_eq_mul_right_iff]; ring

/-- The remaining singleton datum is a nonzero linear functional with the
prescribed compact Levi and upper triangular Lie actions. -/
def Functional (δ : Block ℝ 2) : Prop :=
  ∃ p : (descending 0 δ).Space →ₗ[ℂ] W.Space, p ≠ 0 ∧
    (∀ k x, p ((descending 0 δ).groupAction (Q.levi.compactInclusion k) x) = W.groupAction k (p x)) ∧
    ∀ Y : Q.lie, ∀ x, p ((descending 0 δ).lieAction Y.val x) = W.lieAction Y (p x)

/-- For the positive singleton, nonzero equivariant projection onto the
coefficient line suffices for both conclusions of the head criterion. -/
def FunctionalReduction (δ : Block ℝ 2) : Prop :=
  (δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.induced d] →
    IsRealUnitaryDiscreteBlock (.induced d) →
    ∀ (Q : VoganThetaParabolic R) (W : ModuleRep.{0,0,0} Q.parabolicPair),
    (∀ Y, Y ∈ Q.lie ↔ (A Y).BlockTriangular (OrderDual.toDual ∘ e)) →
    (∀ Y : Q.lie, A (Q.levi.complexInclusion (Q.projection Y)) = blockDiagonalPart ℂ e (A Y.val)) →
    Nonempty (W.Space ≃ₗ[ℂ] ℂ) → (∀ Y x, W.lieAction Y x = tr Y.val • x) →
    Functional Q W δ) → RealPositiveSegmentHead 0 d δ

theorem functionalReduction (δ : Block ℝ 2) : FunctionalReduction d δ := by
  intro h hδ hp hu Q W hq hproj hb ha X hX _
  obtain ⟨p,hp0,hk,hl⟩ := h hδ hp hu Q W hq hproj hb ha
  rw [zero_degree Q hq hproj] at hX
  obtain ⟨c,hc⟩ := coinductionZeroCounit Q.coinductionMap Q.zuckermanMap W X hX
  obtain ⟨f,⟨hf,heq⟩,_⟩ := hc.2.2.2 (descending 0 δ) p hk hl
  have hn : f ≠ 0 := fun h0 => hp0 (by rw [← heq,h0,LinearMap.comp_zero])
  have ht : Nontrivial X.Space := by
    by_contra! hs
    exact hn (LinearMap.ext fun _ => Subsingleton.elim _ _)
  exact ⟨irreducible Q hq d W X (hp.2.2.1 d (by simp)) hb.some ha c hc ht, f,hf,hn⟩

#check FunctionalReduction
end Singleton
end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
