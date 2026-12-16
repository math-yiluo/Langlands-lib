import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorTogether
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorIteration

/-! # The centered swap when the singleton has larger discrete parameter -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear
open Langlands.LocalFactor.Archimedean
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private lowerEndpoint upperEndpoint from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private transpose_of_mutual_surjections from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairWeightedSwap
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem unreflect (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ i) t)
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ)/2))
    (h : CenteredSwap n k J (fun i => -star (x i))) : CenteredSwap n k J x := by
  let C := segmentBlockShape n k
  let τ := permutedBlocks (B := C) swapBlocks J
  let y := permutedParameter (B := C) swapBlocks x
  have hpair (i : Fin 2) : HasBlockHermitianPairing (J i) (J i) := by
    refine segmentQuotientHermitianDual.1 (n i + 1) (n i).succ_pos (δ i) (hδ i).1 (hδ i).2
      (k i) _ rfl (-(k i : ℝ)/2) (J i) (J i) (hJ i) ?_
    rw [show -(-(k i : ℝ)/2) - (k i : ℝ) = -(k i : ℝ)/2 by ring]
    exact hJ i
  obtain ⟨A,hA⟩ := h
  let e := LinearEquiv.ofBijective A.val hA
  refine transpose_of_mutual_surjections (J := J) (τ := τ) (x := x) (y := y)
    (fun i => ⟨(hJ i).1,hpair i⟩) (fun i => ⟨(hJ (swapBlocks⁻¹ i)).1,hpair (swapBlocks⁻¹ i)⟩)
    ?_ ⟨A,hA.2⟩
  exact ⟨⟨e.symm.toLinearMap,LeviTensor.symm_mem_coefficientIntertwiners e A.property⟩,e.symm.surjective⟩

/-- For a rank-two discrete series on both sides, a nonnegative upper gap no
larger than the excess of the singleton discrete parameter implies a swap. -/
def RealDualExteriorDominant : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1)) (J : Blocks ℝ (segmentBlockShape n k))
    (x : Fin 2 → ℂ) (d : Fin 2 → ComplexCharacterData),
    (∀ i, (δ i).IsIrreducibleAdmissible) → (∀ i, IsRealLanglandsParameter (δ i) [.induced (d i)]) →
    (∀ i, IsRealUnitaryDiscreteBlock (.induced (d i))) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ)/2)) →
    (∀ i, n i = 1) → k 1 = 0 →
    let g := upperEndpoint k x 1 - upperEndpoint k x 0
    0 ≤ g → g ≤ (d 1).weight/2 - (d 0).weight/2 → CenteredSwap n k J x

#check RealDualExteriorDominant

theorem realDualExteriorDominant : RealDualExteriorDominant := by
  intro n k δ J x d hδ hd hu hJ hn hk g hg hle
  obtain ⟨m,hm⟩ := exists_nat_gt ((k 0 : ℝ) + 2 - (d 0).weight)
  induction m generalizing δ J d with
  | zero =>
    rw [Nat.cast_zero] at hm
    have hw : 2 ≤ (d 0).weight := by
      exact_mod_cast (show (2 : ℝ) ≤ (d 0).weight by linarith [Nat.cast_nonneg (α := ℝ) (k 0)])
    apply unreflect n k δ J x (fun i => ⟨hδ i,_,.induced (d i),hd i,hu i,rfl⟩) hJ
    refine realDualExteriorIteration n k δ J (fun i => -star (x i)) (fun i => .induced (d i))
      1 0 (d 1) hδ hd hu hJ (by decide) (hn 1) rfl ?_ (Or.inr ⟨hk,hn 0,d 0,rfl,hw,by linarith,?_⟩)
    all_goals
      simp only [g,upperEndpoint,lowerEndpoint,hk,Nat.cast_zero,Complex.neg_re,Complex.star_def,
        Complex.conj_re,realDiscreteParameter] at hg hle ⊢
      linarith
  | succ m ih =>
    choose τ π hτ hτd hπ hstep using fun i : Fin 2 =>
      stepOfRank (hn i) (δ i) (J i) rfl (d i) (hδ i) (hd i) (hu i) (hJ i)
    have hw : 0 < ((d 0).weight : ℝ) := by exact_mod_cast (show 0 < (d 0).weight from (hu 0).2)
    refine realDualExteriorTogether n k δ π J x d hδ hd hu hJ hk hstep ?_ ?_ ?_
    · simp only [g,upperEndpoint,hk,Nat.cast_zero] at hg hle
      linarith
    · simp only [g,upperEndpoint,hk,Nat.cast_zero] at hle
      linarith
    · have h : CenteredSwap n k π x := by
        refine ih τ π (fun i => nextData (d i)) hτ hτd (fun i => nextUnitary (hu i)) hπ ?_ ?_
        · rw [nextWeight,nextWeight]; linarith
        · rw [Nat.cast_succ] at hm
          rw [nextWeight]; linarith
      obtain ⟨f,hf⟩ := h
      exact ⟨f,hf.1⟩

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
