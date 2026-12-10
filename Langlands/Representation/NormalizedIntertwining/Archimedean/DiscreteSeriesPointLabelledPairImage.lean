import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointPairImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.LabelledInducingData

/-! # Pair reversal on a labelled decreasing source -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Assume `DiscreteSeriesEndpointPairIrreducibilityFor` for the field and parameter
system. A regular normalized value from a labelled discrete-series source whose
fine exponents have weakly decreasing real parts has irreducible image if the
target reverses each segment and the given pair fails `SegmentEndpointsSeparated`
at its real endpoints. -/
def DiscreteSeriesLabelledPairImageFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  DiscreteSeriesEndpointPairIrreducibilityFor F S →
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B) (s : Fin B.length → ℂ)
    (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1)) (x : Fin 2 → ℂ)
    (e : (Σ i, Fin (k i + 1)) ≃ Fin B.length) (w : Equiv.Perm (Fin B.length)),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (δ i) y) →
    ¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2) →
    Antitone (fun j => (s j).re) →
    (∀ i j, B.size (e ⟨i, j⟩) = n i + 1) →
    (∀ i j, HEq (π (e ⟨i, j⟩)) (δ i)) →
    (∀ i j, s (e ⟨i, j⟩) = segmentParameter k x (segmentPosition k ⟨i, j⟩)) →
    (∀ i j, (w (e ⟨i, j⟩)).val = (segmentPosition k ⟨i, j.rev⟩).val) →
    ∀ A, IsNormalizedValue S a w π s A → HasIrreducibleImage (inducedRep π s) (inducedLie π s) A.val

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem hasIrreducibleImage_of_relabelled_source {a : Fˣ} {N N' : ℕ}
    {B : BlockShape N} {B' : BlockShape N'} {π : Blocks F B} {π' : Blocks F B'}
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ}
    {w : Equiv.Perm (Fin B.length)} {w' : Equiv.Perm (Fin B'.length)}
    (hN : N = N') (hB : HEq B B') (hπ : HEq π π') (hs : HEq s s') (hw : HEq w w')
    (h : ∀ A, IsNormalizedValue S a w π s A → HasIrreducibleImage (inducedRep π s) (inducedLie π s) A.val)
    {A' : InducedMap π' s' (permutedBlocks w' π') (permutedParameter w' s')}
    (hA' : IsNormalizedValue S a w' π' s' A') : HasIrreducibleImage (inducedRep π' s') (inducedLie π' s') A'.val := by
  subst N'
  cases hB
  cases hπ
  cases hs
  cases hw
  exact h A' hA'

set_option maxHeartbeats 3200000 in
private theorem labelledPairImage_of (hImage : DiscreteSeriesPairImageFor F S) :
    DiscreteSeriesLabelledPairImageFor F S := by
  intro hI a N B π s n k δ x e w hδ hx hs hsize hblocks hparam hw A hA
  let r := ∑ i, (k i + 1)
  have hlen : r = B.length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ((segmentPosition k).symm.trans e)
  let u : Equiv.Perm (Fin r) := ((finCongr hlen).trans e.symm).trans (segmentPosition k)
  let e₀ := (segmentPosition k).trans u⁻¹
  have hu (p : Σ i, Fin (k i + 1)) : u (e₀ p) = segmentPosition k p := by
    exact u.apply_symm_apply _
  have he (p : Σ i, Fin (k i + 1)) : Fin.cast hlen (e₀ p) = e p := by
    have h := hu p
    change segmentPosition k (e.symm (Fin.cast hlen (e₀ p))) = segmentPosition k p at h
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    exact (segmentPosition k).injective h
  let B₀ := permutedShape (segmentShape n k) u⁻¹
  let π₀ := permutedBlocks u⁻¹ (segmentBlocks (n := n) k δ)
  let s₀ := permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x)
  have hs₀ (p : Σ i, Fin (k i + 1)) : s₀ (e₀ p) = s (e p) := by
    change segmentParameter k x (u (e₀ p)) = _
    rw [hu]
    exact (hparam p.1 p.2).symm
  have hanti : Antitone (fun j => (segmentParameter k x (u j)).re) := by
    intro j l hjl
    obtain ⟨p, rfl⟩ := e₀.surjective j
    obtain ⟨q, rfl⟩ := e₀.surjective l
    change (s₀ (e₀ q)).re ≤ (s₀ (e₀ p)).re
    rw [hs₀, hs₀, ← he q, ← he p]
    exact hs hjl
  have hsize₀ (p : Σ i, Fin (k i + 1)) : B₀.size (e₀ p) = B.size (e p) := by
    change n ((segmentPosition k).symm (u (e₀ p))).1 + 1 = _
    rw [hu, Equiv.symm_apply_apply]
    exact (hsize p.1 p.2).symm
  have hblocks₀ (p : Σ i, Fin (k i + 1)) : HEq (π₀ (e₀ p)) (π (e p)) := by
    change HEq (δ ((segmentPosition k).symm (u (e₀ p))).1) (π (e p))
    rw [hu, Equiv.symm_apply_apply]
    exact (hblocks p.1 p.2).symm
  obtain ⟨hN, hB, hπ, ht⟩ := inducingData_heq_of_labels
    (π := π₀) (π' := π) (s := s₀) (s' := s) e₀ e (fun p => congrArg Fin.val (he p)) hsize₀ hblocks₀ hs₀
  have hw₀ : HEq (segmentReversal k * u) w := by
    apply finPermutation_heq_of_val hlen
    intro j
    obtain ⟨⟨i, j⟩, rfl⟩ := e₀.surjective j
    rw [he]
    change (segmentReversal k (u (e₀ ⟨i, j⟩))).val = _
    rw [hu, segmentReversal_position]
    exact (hw i j).symm
  exact hasIrreducibleImage_of_relabelled_source hN hB hπ ht hw₀
    (hImage hI a n k δ x u hδ hx hanti) hA

/-- The labelled pair comparison over both archimedean fields. -/
def DiscreteSeriesLabelledPairImageStatement : Prop :=
  DiscreteSeriesLabelledPairImageFor ℝ realParameterSystem ∧
  DiscreteSeriesLabelledPairImageFor ℂ complexParameterSystem

theorem discreteSeriesLabelledPairImage : DiscreteSeriesLabelledPairImageStatement :=
  ⟨labelledPairImage_of discreteSeriesPairImage.1, labelledPairImage_of discreteSeriesPairImage.2⟩

end Langlands.NormalizedIntertwining.Archimedean
