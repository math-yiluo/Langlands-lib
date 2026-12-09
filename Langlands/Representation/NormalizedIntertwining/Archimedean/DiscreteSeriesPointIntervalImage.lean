import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalGrouping
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRealRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointComplexRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSegmentQuotient

/-! # The realized quotient image of a contiguous segment reversal -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private ReversalRealized from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRealization
open private intervalLengths from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalGrouping

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 2400000 in
private theorem realizes_centered_segmentReversal
    (hR : DiscreteSeriesSegmentRealizationFor F S)
    (a : Fˣ) {m : ℕ} (n k : Fin m → ℕ) (δ : ∀ i, Block F (n i + 1))
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (δ i) x)
    (J : Blocks F (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2))
    (t : Fin m → ℂ) :
    ∃ E : InducedMap J t (permutedBlocks (segmentReversal k) (segmentBlocks k δ))
        (permutedParameter (segmentReversal k) (segmentParameter k t)),
      Function.Injective E.1 ∧
      ∀ A, IsNormalizedValue S a (segmentReversal k) (segmentBlocks k δ) (segmentParameter k t) A →
        LinearMap.range E.1 = LinearMap.range A.1 := by
  let θ (u : Fin m → ℂ) := segmentParameter k (fun i =>
    u i + (((-(k i : ℝ) / 2) + (k i : ℝ) / 2 : ℝ) : ℂ))
  have hr : ReversalRealized S a (segmentBlockShape n k) (segmentShape n k) J
      (segmentBlocks k δ) θ (segmentReversal k) :=
    hR a m n k δ hδ (fun i => -(k i : ℝ) / 2) J hJ 1
  have hθ : θ = segmentParameter k := by
    funext u
    change segmentParameter k (fun i => u i +
      (((-(k i : ℝ) / 2) + (k i : ℝ) / 2 : ℝ) : ℂ)) = segmentParameter k u
    apply congrArg (segmentParameter k)
    funext i
    rw [show -(k i : ℝ) / 2 + (k i : ℝ) / 2 = 0 by ring]
    simp
  rw [hθ] at hr
  obtain ⟨_, E, _, hE, hRange⟩ := hr
  refine ⟨E t, hE t, ?_⟩
  intro A hA
  obtain ⟨P, hP, hPreg, rfl⟩ := hA
  have hdiff : Differentiable ℂ (segmentParameter k) :=
    differentiable_pi.2 fun j => (differentiable_const _).add (differentiable_apply _)
  obtain ⟨Q, hQ, hQreg, hvalue⟩ :=
    exists_restricted_regular _ (segmentParameter k) hdiff P hP t hPreg
  exact hRange t _ ⟨Q, hQ, hQreg, hvalue.symm⟩

private theorem interval_range_of_aligned_data
    (hR : DiscreteSeriesSegmentRealizationFor F S) (a : Fˣ)
    {N m : ℕ} {B : BlockShape N} {π : Blocks F B} {s : Fin B.length → ℂ}
    {w : Equiv.Perm (Fin B.length)}
    (n k : Fin m → ℕ) (δ : ∀ i, Block F (n i + 1))
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (δ i) x)
    (J : Blocks F (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2))
    (t : Fin m → ℂ) (hN : (∑ i, (k i + 1) * (n i + 1)) = N)
    (hB : HEq (segmentShape n k) B) (hπ : HEq (segmentBlocks k δ) π)
    (hs : HEq (segmentParameter k t) s) (hw : HEq (segmentReversal k) w) :
    let C : BlockShape N := ⟨m, (fun i => (k i + 1) * (n i + 1)),
      (fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)), hN⟩
    ∃ E : InducedMap (B := C) J t (permutedBlocks w π) (permutedParameter w s),
      Function.Injective E.1 ∧
      ∀ A, IsNormalizedValue S a w π s A → LinearMap.range E.1 = LinearMap.range A.1 := by
  subst N
  have hBeq := eq_of_heq hB
  subst B
  have hπeq := eq_of_heq hπ
  have hseq := eq_of_heq hs
  have hweq := eq_of_heq hw
  subst π s w
  exact realizes_centered_segmentReversal hR a n k δ hδ J hJ t

/-- The image of the normalized reversal of a contiguous decreasing segment is
the induction of its segment quotient and the singleton segment quotients. -/
def DiscreteSeriesIntervalImageFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B) (s : Fin B.length → ℂ),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (start extra : ℕ) (h : start + (extra + 1) ≤ B.length),
    let b : Fin B.length := ⟨start, by omega⟩
    let w := reverseInterval start (extra + 1) h
    (∀ j : Fin B.length, start ≤ j.val → j.val < start + (extra + 1) →
      B.size j = B.size b ∧ HEq (π j) (π b) ∧ s j = s b - ((j.val - start : ℕ) : ℂ)) →
    ∃ (m : ℕ) (n k : Fin m → ℕ) (δ : ∀ i, Block F (n i + 1))
      (J : Blocks F (segmentBlockShape n k)) (t : Fin m → ℂ),
      (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (δ i) x) ∧
      (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) ∧
      m = B.length - extra ∧ k = intervalLengths start extra ∧
      ∃ (hN : (∑ i, (k i + 1) * (n i + 1)) = N),
        HEq (segmentShape n k) B ∧ HEq (segmentBlocks k δ) π ∧ HEq (segmentParameter k t) s ∧
        HEq (segmentReversal k) w ∧
        let C : BlockShape N := ⟨m, (fun i => (k i + 1) * (n i + 1)),
          (fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)), hN⟩
        ∃ E : InducedMap (B := C) J t (permutedBlocks w π) (permutedParameter w s),
          Function.Injective E.1 ∧
          ∀ A, IsNormalizedValue S a w π s A → LinearMap.range E.1 = LinearMap.range A.1

private theorem intervalImage (hG : DiscreteSeriesIntervalGroupingFor F S)
    (hR : DiscreteSeriesSegmentRealizationFor F S) (hQ : SegmentQuotientExistenceFor F S) :
    DiscreteSeriesIntervalImageFor F S := by
  intro a N B π s hπ start extra h b w hslot
  obtain ⟨m, n, k, δ, t, hδ, hm, hk, hN, hB, hblocks, hparams, hw⟩ :=
    hG N B π s hπ start extra h hslot
  choose J hJ using fun i => hQ (n i + 1) (n i).succ_pos (δ i) (hδ i).1 (hδ i).2
    (k i) (-(k i : ℝ) / 2)
  exact ⟨m, n, k, δ, J, t, hδ, hJ, hm, hk, hN, hB, hblocks, hparams, hw,
    interval_range_of_aligned_data hR a n k δ hδ J hJ t hN hB hblocks hparams hw⟩

/-- The contiguous interval reversal image is realized over both archimedean fields. -/
def DiscreteSeriesIntervalImageStatement : Prop :=
  DiscreteSeriesIntervalImageFor ℝ realParameterSystem ∧
    DiscreteSeriesIntervalImageFor ℂ complexParameterSystem

theorem discreteSeriesIntervalImage : DiscreteSeriesIntervalImageStatement :=
  ⟨intervalImage discreteSeriesIntervalGrouping.1 realDiscreteSeriesSegmentRealization
      realSegmentQuotientExistence,
    intervalImage discreteSeriesIntervalGrouping.2 complexDiscreteSeriesSegmentRealization
      complexSegmentQuotientExistence⟩

end Langlands.NormalizedIntertwining.Archimedean
