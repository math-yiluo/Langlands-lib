import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalPairedBlocks

/-! # Individual segment realizations suffice for the discrete series point theorem -/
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
open SingleTranslation

/-- A segment built from a real character gives a line with its specified
infinitesimal action on the standard diagonal. -/
def RealCharacterSegmentLine : Prop :=
  ∀ (k : ℕ) (δ : Block ℝ 1) (J : Block ℝ (k+1)) (d : RealCharacterData),
    δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.character d] →
    IsRealUnitaryDiscreteBlock (.character d) →
    IsSegmentQuotient J δ k Nat.one_pos (Nat.mul_one _) (-(k : ℝ)/2) →
    Nonempty ((realBlockPairModule J).Space ≃ₗ[ℂ] ℂ) ∧
    ∀ i x, (realBlockPairModule J).lieAction
      (translationDiagonalLie (Equiv.refl _) (fun _ => rfl) (Pi.single i 1)) x = d.exponent • x

section Lines
variable (k : ℕ) (d : ComplexCharacterData) (J : Block ℝ ((k+1)+(k+1)))
local notation "r" => (k+1)
local notation "hr" => Nat.succ_pos k
local notation "e" => mergedComplexLeviGrade r
local notation "σ" => mergedComplexLeviPairing r
local notation "hσ" => mergedComplexLeviPairing_involutive r

/-- The unshifted complex Levi line for a paired segment. -/
def RealOriginalSegmentLine : Prop :=
  ∃ (Q : VoganThetaParabolic (glReal (r+r)))
    (hQ : ∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ A).BlockTriangular (OrderDual.toDual ∘ e))
    (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ),
    RealPairedSegmentLine k 0 d J Q hQ α D j

/-- A raised discrete series segment and the two compatible line inductions
for translation back to the original segment. -/
def RealRaisedSegmentLines (l : ℕ) : Prop :=
  ∃ (m : ℕ) (δ' : Block ℝ 2) (X : Block ℝ (r+r))
    (Q : VoganThetaParabolic (glReal (r+r)))
    (hQ : ∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ A).BlockTriangular (OrderDual.toDual ∘ e))
    (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (D : ModuleRep.{0,0,0} Q.parabolicPair) (j : ℕ),
    let F := realSegmentExtremalCoefficient (m := m) σ hσ e (mergedComplexLeviGrade_reversed r) Q hQ
      (half hr 0) (half hr 1) (disjoint hr) (grade_order hr)
    l ≤ m ∧ δ'.IsIrreducibleAdmissible ∧
    IsDiscreteSeriesBlock realParameterSystem δ' (realDiscreteParameter (.induced d) + m) ∧
    IsSegmentQuotient X δ' k (by decide) (Nat.mul_two _) (-(k : ℝ)/2) ∧
    RealPairedSegmentLine k m d X Q hQ α D j ∧
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j
      (D.tensorProduct F (fun _ _ h => Q.intermediateTangent_one h)) (realBlockPairModule J)
end Lines

/-- Individual realization conditions on segments built from a real discrete
series of rank two. -/
def RealDiscreteSegmentLines : Prop :=
  ∀ (k : ℕ) (δ : Block ℝ 2) (J : Block ℝ ((k+1)+(k+1))) (d : ComplexCharacterData),
    δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.induced d] →
    IsRealUnitaryDiscreteBlock (.induced d) →
    IsSegmentQuotient J δ k (by decide) (Nat.mul_two _) (-(k : ℝ)/2) →
    RealOriginalSegmentLine k d J ∧ ∀ l, RealRaisedSegmentLines k d J l

section Individual
variable {n N : ℕ} (k : ℕ) (δ : Block ℝ (n+1)) (J : Block ℝ N) (s : ℂ) (d : RealBlock)
   (h : (k+1)*(n+1) = N) (hδ : δ.IsIrreducibleAdmissible) (hd : IsRealLanglandsParameter δ [d])
   (hu : IsRealUnitaryDiscreteBlock d) (hJ : IsSegmentQuotient J δ k (Nat.succ_pos n) h (-(k : ℝ)/2))
include hδ hd hu hJ
private theorem fixed (hc : RealCharacterSegmentLine) (hp : RealDiscreteSegmentLines) :
    RealDiagonalFixedBlock J k s d := by
  have hR := (RealCartanBlockLayout.realRank_singleton d).symm.trans hd.1
  have ht := realDiscreteParameter_rank hd hu
  cases d with
  | character a =>
    change 1 = n + 1 at hR
    obtain rfl : n = 0 := by omega
    obtain rfl : N = k+1 := h.symm.trans (Nat.mul_one _)
    obtain ⟨hl,ha⟩ := hc k δ J a hδ hd hu hJ
    exact realDiagonalFixedCharacter k s a J hl ha
  | induced a =>
    change 2 = n + 1 at hR
    obtain rfl : n = 1 := by omega
    obtain rfl : N = (k+1)+(k+1) := h.symm.trans (Nat.mul_two _)
    obtain ⟨Q,hQ,α,D,j,hL⟩ := (hp k δ J a hδ hd hu hJ).1
    exact realDiagonalFixedPaired k a J Q hQ α D j s ((ht.resolve_left (by simp)).2.le) hL

private theorem raised (hp : RealDiscreteSegmentLines) (ht : 0 < realDiscreteParameter d) (l : ℕ) :
    ∃ (m : ℕ) (δ' : Block ℝ (n+1)) (X : Block ℝ N), l ≤ m ∧ δ'.IsIrreducibleAdmissible ∧
      IsDiscreteSeriesBlock realParameterSystem δ' (realDiscreteParameter d + m) ∧
      IsSegmentQuotient X δ' k (Nat.succ_pos n) h (-(k : ℝ)/2) ∧ RealDiagonalRaisedBlock X J k m s d := by
  obtain rfl : n = 1 := ((realDiscreteParameter_rank hd hu).resolve_left fun e => ht.ne' e.2).1
  obtain rfl : N = (k+1)+(k+1) := h.symm.trans (Nat.mul_two _)
  cases d with
  | character a => exact (lt_irrefl _ ht).elim
  | induced a =>
    obtain ⟨m,δ',X,Q,hQ,α,D,j,hm,hδ',ht',hX,hL,hT⟩ := (hp k δ J a hδ hd hu hJ).2 l
    exact ⟨m,δ',X,hm,hδ',ht',hX,realDiagonalRaisedPaired k m a X J Q hQ α D j s ht.le hL hT⟩
end Individual

/-- The two individual line conditions imply the image and holomorphy
assertions at the point over both archimedean fields. -/
def RealIndividualSegmentReductionStatement : Prop :=
  RealCharacterSegmentLine → RealDiscreteSegmentLines → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realIndividualSegmentReduction : RealIndividualSegmentReductionStatement := by
  intro hc hp
  apply realDiagonalShiftReduction
  intro n k δ J x d hδ hd hu hJ _ _ _ g _ _ i j hij _ ht hu' hut hb
  obtain ⟨m,δ₀,X,hm,h₀,hz,hX,hp'⟩ := raised (k i) (δ i) (J i) (x i) (d i) rfl
    (hδ i) (hd i) (hu i) (hJ i) hp ht (k 0)
  have hq := fixed (k j) (δ j) (J j) (x j) (d j) rfl (hδ j) (hd j) (hu j) (hJ j) hc hp
  let δ' := Function.update δ i δ₀
  let π : Blocks ℝ (segmentBlockShape n k) := Function.update J i X
  have he : π j = J j := Function.update_of_ne hij.symm _ _
  have hi : π i = X := Function.update_self _ _ _
  rw [← hi] at hp'
  obtain ⟨hshift,hdiag⟩ := realDiagonalSegmentImage n k π J x d i j m hu hij he hu' hut hb hp' (he ▸ hq)
  refine ⟨m,δ',π,hm,?_,?_,hshift,he,hdiag⟩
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

#check RealCharacterSegmentLine
#check RealOriginalSegmentLine
#check RealRaisedSegmentLines
#check RealDiscreteSegmentLines
#check RealIndividualSegmentReductionStatement
end Langlands.NormalizedIntertwining.Archimedean
