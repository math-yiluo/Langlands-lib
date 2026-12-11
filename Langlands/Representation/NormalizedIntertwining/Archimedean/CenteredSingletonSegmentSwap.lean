import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.PairSwapWithTerminalBlock

/-! # Singleton swaps at the endpoints of centered segments -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private lowerEndpoint upperEndpoint swapPair swappedDiscreteBlocks swappedSegmentQuotients
  inducedSurjection_transport from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A reverse swap at the upper or lower end of a centered segment, when the
other segment consists of a single entry less than one unit from that end. -/
def CenteredSingletonSegmentReverseSwapFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1))
    (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    ((k 1 = 0 ∧ upperEndpoint k x 0 ≤ upperEndpoint k x 1 ∧
      upperEndpoint k x 1 - upperEndpoint k x 0 < 1) ∨
      (k 0 = 0 ∧ lowerEndpoint k x 0 ≤ lowerEndpoint k x 1 ∧
        lowerEndpoint k x 1 - lowerEndpoint k x 0 < 1)) →
    ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x,
      Function.Surjective T.1

variable {F : Type} [RCLike F]

/-- A surjection exchanging the two given blocks and their shifts. -/
abbrev OrderedPairSwapSurjection {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (A : Block F a) (B : Block F b) (z w : ℂ) : Prop :=
  ∃ Q : InducedMap (orderedPairInducingBlocks (ha := ha) (hb := hb) (h := rfl) A B) ![z, w]
      (orderedPairInducingBlocks (ha := hb) (hb := ha) (h := Nat.add_comm b a) B A) ![w, z],
    Function.Surjective Q.1

private theorem orderedData_of_segmentPair {a b M : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = M)
    (n k : Fin 2 → ℕ) (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ)
    (ρ : Equiv.Perm (Fin 2)) (A : Block F a) (B : Block F b)
    (hRankA : (k (ρ⁻¹ 0) + 1) * (n (ρ⁻¹ 0) + 1) = a)
    (hRankB : (k (ρ⁻¹ 1) + 1) * (n (ρ⁻¹ 1) + 1) = b)
    (hA : HEq (J (ρ⁻¹ 0)) A) (hB : HEq (J (ρ⁻¹ 1)) B) :
    let C := segmentBlockShape n k
    (∑ i, (k i + 1) * (n i + 1)) = M ∧
      HEq (permutedShape C ρ) (orderedPairInducingShape ha hb h) ∧
      HEq (permutedBlocks (B := C) ρ J) (orderedPairInducingBlocks (ha := ha) (hb := hb) (h := h) A B) ∧
      HEq (permutedParameter (B := C) ρ x) (![x (ρ⁻¹ 0), x (ρ⁻¹ 1)] : Fin 2 → ℂ) := by
  intro C
  refine inducingData_heq_of_labels (F := F) (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2))
    (fun _ => rfl) ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hRankA
    · exact hRankB
  · intro i
    fin_cases i
    · exact hA
    · exact hB
  · intro i
    fin_cases i <;> rfl

private theorem orderedSwap_of_segmentPair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (n k : Fin 2 → ℕ) (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ)
    (A : Block F a) (B : Block F b)
    (hRankA : (k 1 + 1) * (n 1 + 1) = a) (hRankB : (k 0 + 1) * (n 0 + 1) = b)
    (hA : HEq (J (1 : Fin 2)) A) (hB : HEq (J (0 : Fin 2)) B)
    (h : ∃ T : InducedMap (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x) J x,
      Function.Surjective T.1) :
    OrderedPairSwapSurjection ha hb A B (x 1) (x 0) := by
  obtain ⟨hN, hSrc, hΓ, hv⟩ := orderedData_of_segmentPair ha hb rfl n k J x swapBlocks A B
    hRankA hRankB hA hB
  obtain ⟨_, hTgt, hΞ, hw⟩ := orderedData_of_segmentPair hb ha (Nat.add_comm b a) n k J x 1 B A
    hRankB hRankA hB hA
  exact inducedSurjection_transport hN hSrc hΓ hv hTgt hΞ hw h

private def singletonSegmentBlocks (n : Fin 2 → ℕ) (b : ℕ) (D : Block F (n 0 + 1))
    (J : Block F ((b + 1) * (n 1 + 1))) :
    Blocks F (segmentBlockShape n ![0, b]) :=
  Fin.cases (motive := fun i => Block F ((segmentBlockShape n ![0, b]).size i))
    (cast (congrArg (Block F) (Nat.one_mul (n 0 + 1)).symm) D)
    (fun i => (show (0 : Fin 1) = i from Subsingleton.elim _ _) ▸ J)

private theorem isSegmentQuotient_cast_self_zero {d N : ℕ} (D : Block F d)
    (hD : D.IsIrreducibleAdmissible) (hd : 0 < d) (hN : (0 + 1) * d = N) :
    IsSegmentQuotient (cast (congrArg (Block F) ((Nat.one_mul d).symm.trans hN)) D)
      D 0 hd hN (-((0 : ℕ) : ℝ) / 2) := by
  have h : d = N := (Nat.one_mul d).symm.trans hN
  cases h
  exact isSegmentQuotient_self_zero D hD hd hN

/-- The two endpoint swaps in the ordered-pair shapes used for induction in
stages. The underlying discrete label of the singleton is \(0\). -/
def CenteredSingletonSegmentOrderedSwapsFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n : Fin 2 → ℕ) (b : ℕ) (δ : ∀ i, Block F (n i + 1))
    (J : Block F ((b + 1) * (n 1 + 1))) (z w : ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t) →
    IsSegmentQuotient J (δ 1) b (Nat.succ_pos _) rfl (-(b : ℝ) / 2) →
    ((w.re + (b : ℝ) / 2 ≤ z.re → z.re - (w.re + (b : ℝ) / 2) < 1 →
      OrderedPairSwapSurjection (Nat.succ_pos (n 0)) (Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos (n 1)))
        (δ 0) J z w) ∧
      (z.re ≤ w.re - (b : ℝ) / 2 → w.re - (b : ℝ) / 2 - z.re < 1 →
        OrderedPairSwapSurjection (Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos (n 1))) (Nat.succ_pos (n 0))
          J (δ 0) w z))

set_option maxHeartbeats 3200000 in
theorem centeredSingletonSegmentOrderedSwaps_of_reverseSwap [MeasurableSpace F] {S : ParameterSystem F}
    (hSwap : CenteredSingletonSegmentReverseSwapFor F S) : CenteredSingletonSegmentOrderedSwapsFor F S := by
  intro n b δ J z w hδ hJ
  let k : Fin 2 → ℕ := ![0, b]
  let x : Fin 2 → ℂ := ![z, w]
  let K := singletonSegmentBlocks n b (δ 0) J
  have hK (i : Fin 2) : IsSegmentQuotient (K i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2) := by
    fin_cases i
    · exact isSegmentQuotient_cast_self_zero
        (δ 0) (hδ 0).1 (Nat.succ_pos _) (N := (0 + 1) * (n 0 + 1)) rfl
    · exact hJ
  have hd : HEq (K (0 : Fin 2)) (δ 0) := cast_heq _ _
  have hj : HEq (K (1 : Fin 2)) J := HEq.rfl
  have hr := Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos (n 1))
  constructor
  · intro hmax hgap
    have hmax' : upperEndpoint (swapPair k) (swapPair x) 0 ≤ upperEndpoint (swapPair k) (swapPair x) 1 := by
      simpa [k, x, upperEndpoint, swapPair, swapBlocks] using hmax
    have hgap' : upperEndpoint (swapPair k) (swapPair x) 1 - upperEndpoint (swapPair k) (swapPair x) 0 < 1 := by
      simpa [k, x, upperEndpoint, swapPair, swapBlocks] using hgap
    have h := hSwap (swapPair n) (swapPair k) (swappedDiscreteBlocks δ) (swappedSegmentQuotients K)
      (swapPair x) (fun i => hδ (swapBlocks⁻¹ i)) (fun i => hK (swapBlocks⁻¹ i))
      (Or.inl ⟨rfl, hmax', hgap'⟩)
    exact orderedSwap_of_segmentPair (Nat.succ_pos (n 0)) hr (swapPair n) (swapPair k)
      (swappedSegmentQuotients K) (swapPair x) (δ 0) J (Nat.one_mul _) rfl hd hj h
  · intro hmin hgap
    have hmin' : lowerEndpoint k x 0 ≤ lowerEndpoint k x 1 := by
      simpa [k, x, lowerEndpoint] using hmin
    have hgap' : lowerEndpoint k x 1 - lowerEndpoint k x 0 < 1 := by
      simpa [k, x, lowerEndpoint] using hgap
    have h := hSwap n k δ K x hδ hK (Or.inr ⟨rfl, hmin', hgap'⟩)
    exact orderedSwap_of_segmentPair hr (Nat.succ_pos (n 0)) n k K x J (δ 0) rfl (Nat.one_mul _) hj hd h

/-- The upper and lower ordered singleton swaps follow from coarse reverse
swaps in the same endpoint bands. -/
def CenteredSingletonSegmentOrderedSwapsStatement : Prop :=
  (CenteredSingletonSegmentReverseSwapFor ℝ realParameterSystem →
    CenteredSingletonSegmentOrderedSwapsFor ℝ realParameterSystem) ∧
  (CenteredSingletonSegmentReverseSwapFor ℂ complexParameterSystem →
    CenteredSingletonSegmentOrderedSwapsFor ℂ complexParameterSystem)

theorem centeredSingletonSegmentOrderedSwaps : CenteredSingletonSegmentOrderedSwapsStatement :=
  ⟨centeredSingletonSegmentOrderedSwaps_of_reverseSwap, centeredSingletonSegmentOrderedSwaps_of_reverseSwap⟩

end Langlands.NormalizedIntertwining.Archimedean
