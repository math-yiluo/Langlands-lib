import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredSingletonLatticeReduction
import Langlands.Representation.Archimedean.RealSwapSurjectiveProof

/-! # The real lattice swap at the upper endpoint -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private lowerEndpoint upperEndpoint swapPair swappedDiscreteBlocks swappedSegmentQuotients from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private offLattice_reflection offLattice_swap from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeSwap

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem twice_discreteParameter_int {d : ℕ} {D : Block ℝ d} {t : ℝ}
    (hD : IsDiscreteSeriesBlock realParameterSystem D t) :
    ∃ m : ℤ, 2 * t = m := by
  obtain ⟨p, _, _, hp⟩ := hD
  change realDiscreteParameter p = t at hp
  rw [← hp]
  cases p with
  | character c => exact ⟨0, by simp [realDiscreteParameter]⟩
  | induced c => exact ⟨c.weight, by unfold realDiscreteParameter; ring⟩

private theorem lowerGap_onLattice {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} {t : Fin 2 → ℝ}
    (ht : ∃ q : ℤ, 2 * (t 0 + t 1) = q) (hx : ¬ RealCenteredPairOffLattice k x t) :
    ∃ z : ℤ, lowerEndpoint k x 1 - lowerEndpoint k x 0 - (t 0 + t 1) = z := by
  unfold RealCenteredPairOffLattice at hx
  push Not at hx
  obtain ⟨i, j, hne, z, hz⟩ := hx
  obtain ⟨q, hq⟩ := ht
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · refine ⟨-z - q, ?_⟩
    change lowerEndpoint k x 0 - lowerEndpoint k x 1 - (t 0 + t 1) = z at hz
    push_cast
    linarith
  · exact ⟨z, by simpa [add_comm] using hz⟩
  · exact (hne rfl).elim

private theorem unitBand_halfIntegral {g : ℝ} (h₀ : 0 ≤ g) (h₁ : g < 1)
    (h₂ : ∃ m : ℤ, 2 * g = m) : g = 0 ∨ g = 1 / 2 := by
  obtain ⟨m, hm⟩ := h₂
  have hlo : (0 : ℤ) ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by linarith)
  have hhi : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by linarith)
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · left
    norm_num at hm
    linarith
  · right
    norm_num at hm
    linarith

private theorem upperGap_eq_of_onLattice {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} {t : Fin 2 → ℝ}
    (ht : ∃ q : ℤ, 2 * (t 0 + t 1) = q) (hx : ¬ RealCenteredPairOffLattice k x t)
    (hmax : upperEndpoint k x 0 ≤ upperEndpoint k x 1) (hgap : upperEndpoint k x 1 - upperEndpoint k x 0 < 1) :
    upperEndpoint k x 1 - upperEndpoint k x 0 = 0 ∨ upperEndpoint k x 1 - upperEndpoint k x 0 = 1 / 2 := by
  obtain ⟨z, hz⟩ := lowerGap_onLattice ht hx
  obtain ⟨q, hq⟩ := ht
  refine unitBand_halfIntegral (sub_nonneg.mpr hmax) hgap ⟨2 * (z + (k 1 : ℤ) - (k 0 : ℤ)) + q, ?_⟩
  push_cast
  unfold upperEndpoint lowerEndpoint at *
  linarith

private theorem lowerGap_eq_of_onLattice {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} {t : Fin 2 → ℝ}
    (ht : ∃ q : ℤ, 2 * (t 0 + t 1) = q) (hx : ¬ RealCenteredPairOffLattice k x t)
    (hmin : lowerEndpoint k x 0 ≤ lowerEndpoint k x 1) (hgap : lowerEndpoint k x 1 - lowerEndpoint k x 0 < 1) :
    lowerEndpoint k x 1 - lowerEndpoint k x 0 = 0 ∨ lowerEndpoint k x 1 - lowerEndpoint k x 0 = 1 / 2 := by
  obtain ⟨z, hz⟩ := lowerGap_onLattice ht hx
  obtain ⟨q, hq⟩ := ht
  refine unitBand_halfIntegral (sub_nonneg.mpr hmin) hgap ⟨2 * z + q, ?_⟩
  push_cast
  linarith

private theorem inducedBijection_transport {N M : ℕ} {B C : BlockShape N} {B' C' : BlockShape M}
    {π : Blocks ℝ B} {π' : Blocks ℝ B'} {τ : Blocks ℝ C} {τ' : Blocks ℝ C'}
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} {t : Fin C.length → ℂ} {t' : Fin C'.length → ℂ}
    (hN : N = M) (hB : HEq B B') (hπ : HEq π π') (hs : HEq s s')
    (hC : HEq C C') (hτ : HEq τ τ') (ht : HEq t t')
    (h : ∃ A : InducedMap π s τ t, Function.Bijective A.1) :
    ∃ A : InducedMap π' s' τ' t', Function.Bijective A.1 := by
  subst M
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hC
  cases hπ
  cases hs
  cases hτ
  cases ht
  exact h

set_option maxHeartbeats 2400000 in
private theorem bijectiveTranspose {N : ℕ} {B C : BlockShape N} {π : Blocks ℝ B} {τ : Blocks ℝ C}
    {s : Fin B.length → ℂ} {t : Fin C.length → ℂ}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ HasBlockHermitianPairing (π i) (π i))
    (hτ : ∀ i, (τ i).IsIrreducibleAdmissible ∧ HasBlockHermitianPairing (τ i) (τ i))
    (h : ∃ A : InducedMap π (fun i => -star (s i)) τ (fun i => -star (t i)), Function.Bijective A.1) :
    ∃ T : InducedMap τ t π s, Function.Surjective T.1 := by
  obtain ⟨A, hA⟩ := h
  let e := LinearEquiv.ofBijective A.val hA
  have Hπ (i : Fin B.length) := And.intro (hπ i).1 (hπ i)
  have Hτ (i : Fin C.length) := And.intro (hτ i).1 (hτ i)
  obtain ⟨T, hT⟩ := inducedHermitianTranspose.1 N B C π π τ τ Hπ Hτ s t ⟨A, hA.surjective⟩
  obtain ⟨U, hU⟩ := inducedHermitianTranspose.1 N C B τ τ π π Hτ Hπ t s
    ⟨⟨e.symm.toLinearMap, LeviTensor.symm_mem_coefficientIntertwiners e A.property⟩, e.symm.surjective⟩
  refine ⟨T, RealSwapSurjective.surjective_of_injective
    (isAdmissibleGKModule_inducedRep t (fun i => (hτ i).1.2))
    (isAdmissibleGKModule_inducedRep s (fun i => (hπ i).1.2))
    (kFiniteRep_isFiniteVector _ _)
    (kFiniteRep_continuous (inducedSpace π s) (fun _ hf => hf.1) _)
    T.1 (HarishChandraPair.mem_coefficientIntertwiners.mp T.2).1 hT
    U.1 (HarishChandraPair.mem_coefficientIntertwiners.mp U.2).1 hU⟩

/-- In the real rank-two lattice case, an isomorphism moving a singleton
through a longer segment to the second position. The upper endpoint gap is
either zero or one half. -/
def RealRankTwoLatticeUpperSingletonSwap : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    (∃ i, n i = 1) → 0 < k 0 → k 1 = 0 → ¬ RealCenteredPairOffLattice k x t →
    (upperEndpoint k x 1 - upperEndpoint k x 0 = 0 ∨ upperEndpoint k x 1 - upperEndpoint k x 0 = 1 / 2) →
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x, Function.Bijective T.1

set_option maxHeartbeats 4900000 in
theorem realRankTwoLatticeSingletonReverseSwap_of_upper
    (hUpper : RealRankTwoLatticeUpperSingletonSwap) : RealRankTwoLatticeSingletonReverseSwap := by
  intro n k δ J x t hδ hJ hTwo hLen hLat hBand
  obtain ⟨t₀, ht₀⟩ := twice_discreteParameter_int (hδ 0).2
  obtain ⟨t₁, ht₁⟩ := twice_discreteParameter_int (hδ 1).2
  have ht : ∃ q : ℤ, 2 * (t 0 + t 1) = q := ⟨t₀ + t₁, by push_cast; linarith⟩
  rcases hBand with ⟨hk, hmax, hgap⟩ | ⟨hk, hmin, hgap⟩
  · have hk₀ : 0 < k 0 := by omega
    obtain ⟨A, hA⟩ := hUpper n k δ J x t hδ hJ hTwo hk₀ hk hLat (upperGap_eq_of_onLattice ht hLat hmax hgap)
    exact ⟨A, hA.surjective⟩
  · let C := segmentBlockShape n k
    let C' := segmentBlockShape (swapPair n) (swapPair k)
    let J' := swappedSegmentQuotients J
    let y := permutedParameter (B := C) swapBlocks x
    let xD : Fin 2 → ℂ := fun i => -star (x i)
    let yD : Fin 2 → ℂ := fun i => -star (y i)
    let x' := swapPair xD
    have hTwo' : ∃ i, swapPair n i = 1 := by
      obtain ⟨i, hi⟩ := hTwo
      exact ⟨swapBlocks i, by change n (swapBlocks.symm (swapBlocks i)) = 1; rwa [Equiv.symm_apply_apply]⟩
    have hk₁ : 0 < swapPair k 0 := by
      change 0 < k 1
      omega
    have hLat' : ¬ RealCenteredPairOffLattice (swapPair k) x' (swapPair t) := by
      intro h
      apply hLat
      have hInvol {α : Type} (f : Fin 2 → α) : swapPair (swapPair f) = f :=
        funext fun i => congrArg f (Equiv.swap_apply_self _ _ i)
      have h' := offLattice_reflection (offLattice_swap h)
      simpa [x', hInvol, xD] using h'
    have hgap' : upperEndpoint (swapPair k) x' 1 - upperEndpoint (swapPair k) x' 0 =
        lowerEndpoint k x 1 - lowerEndpoint k x 0 := by
      change (-star (x 0)).re + (k 0 : ℝ) / 2 - ((-star (x 1)).re + (k 1 : ℝ) / 2) =
        lowerEndpoint k x 1 - lowerEndpoint k x 0
      simp only [lowerEndpoint, Complex.neg_re, Complex.star_def, Complex.conj_re]
      ring
    have h := hUpper (swapPair n) (swapPair k) (swappedDiscreteBlocks δ) J' x' (swapPair t)
      (fun i => hδ (swapBlocks⁻¹ i)) (fun i => hJ (swapBlocks⁻¹ i)) hTwo' hk₁ hk hLat'
      (by rw [hgap']; exact lowerGap_eq_of_onLattice ht hLat hmin hgap)
    have hIndex (i : Fin 2) : swapBlocks⁻¹ (swapBlocks⁻¹ i) = i := Equiv.swap_apply_self _ _ _
    have hSource := inducingData_heq_of_labels (F := ℝ)
      (π := permutedBlocks (B := C') swapBlocks J') (s := permutedParameter (B := C') swapBlocks x')
      (π' := J) (s' := xD) (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl)
      (fun i => congrArg (fun j => (k j + 1) * (n j + 1)) (hIndex i))
      (fun i => by change HEq (J (swapBlocks⁻¹ (swapBlocks⁻¹ i))) (J i); rw [hIndex])
      (fun i => congrArg xD (hIndex i))
    have hTarget := inducingData_heq_of_labels (F := ℝ) (π := J') (s := x')
      (π' := permutedBlocks (B := C) swapBlocks J) (s' := yD)
      (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => rfl)
    have hJp (i : Fin 2) : HasBlockHermitianPairing (J i) (J i) := by
      refine segmentQuotientHermitianDual.1 (n i + 1) (n i).succ_pos (δ i) (hδ i).1 ⟨t i, (hδ i).2⟩
        (k i) _ rfl (-(k i : ℝ) / 2) (J i) (J i) (hJ i) ?_
      rw [show -(-(k i : ℝ) / 2) - (k i : ℝ) = -(k i : ℝ) / 2 by ring]
      exact hJ i
    apply bijectiveTranspose (s := x) (t := y) (π := J) (τ := permutedBlocks (B := C) swapBlocks J)
      (fun i => ⟨(hJ i).1, hJp i⟩) (fun i => ⟨(hJ (swapBlocks⁻¹ i)).1, hJp (swapBlocks⁻¹ i)⟩)
    exact inducedBijection_transport hSource.1 hSource.2.1 hSource.2.2.1 hSource.2.2.2
      hTarget.2.1 hTarget.2.2.1 hTarget.2.2.2 h

/-- The point assertions of Mœglin–Waldspurger I.8 (ii) follow from the
upper singleton swap at the two real lattice gaps. -/
def RealLatticeUpperSingletonReductionStatement : Prop :=
  RealRankTwoLatticeUpperSingletonSwap → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realLatticeUpperSingletonReduction : RealLatticeUpperSingletonReductionStatement :=
  fun hUpper => realCenteredSingletonLatticeReduction (realRankTwoLatticeSingletonReverseSwap_of_upper hUpper)

end Langlands.NormalizedIntertwining.Archimedean
