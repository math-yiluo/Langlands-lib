import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteOffLatticeInversion
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction

/-! # The real centered pair quotient off the lattice -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric

open private lowerEndpoint PairQuotient segmentConcatenationQuotient from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus
open private regular_of_antitone from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DecreasingDiscreteInductionReorder

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In both orientations the lower-endpoint difference, minus the sum of
the two discrete parameters, lies outside the integer lattice. -/
def RealCenteredPairOffLattice (k : Fin 2 → ℕ) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ) : Prop :=
  ∀ i j : Fin 2, i ≠ j → ∀ z : ℤ, lowerEndpoint k x i - lowerEndpoint k x j - (t i + t j) ≠ z

private theorem crossDifference_offLattice {k : Fin 2 → ℕ} {x : Fin 2 → ℂ} {t : Fin 2 → ℝ}
    (hx : RealCenteredPairOffLattice k x t) {i j : Fin (∑ l, (k l + 1))}
    (hne : ((segmentPosition k).symm i).1 ≠ ((segmentPosition k).symm j).1) :
    ∀ z : ℤ, (segmentParameter k x i - segmentParameter k x j).re -
      (t ((segmentPosition k).symm i).1 + t ((segmentPosition k).symm j).1) ≠ z := by
  obtain ⟨⟨p, c⟩, rfl⟩ := (segmentPosition k).surjective i
  obtain ⟨⟨q, d⟩, rfl⟩ := (segmentPosition k).surjective j
  simp only [Equiv.symm_apply_apply, segmentParameter_position, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re] at hne ⊢
  intro z hz
  have h := hx p q hne (z - (k p : ℤ) + (c.val : ℤ) + (k q : ℤ) - (d.val : ℤ))
  push_cast at h
  unfold lowerEndpoint at h
  exact h (by linarith)

private theorem decreasingInverse_inversion_between_segments (k : Fin 2 → ℕ) (x : Fin 2 → ℂ)
    (u : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hu : Antitone (fun j => (segmentParameter k x (u j)).re))
    {i j : Fin (∑ l, (k l + 1))} (hij : (i, j) ∈ permutationInversions (∑ l, (k l + 1)) u⁻¹) :
    ((segmentPosition k).symm i).1 ≠ ((segmentPosition k).symm j).1 := by
  obtain ⟨hlt, hinv⟩ := (mem_permutationInversions_iff _ _ _).mp hij
  have horder := hu hinv.le
  change (segmentParameter k x (u (u.symm i))).re ≤ (segmentParameter k x (u (u.symm j))).re at horder
  simp only [Equiv.apply_symm_apply] at horder
  obtain ⟨⟨p, c⟩, rfl⟩ := (segmentPosition k).surjective i
  obtain ⟨⟨q, d⟩, rfl⟩ := (segmentPosition k).surjective j
  simp only [Equiv.symm_apply_apply] at *
  intro hpq
  subst q
  rcases (BlockShape.finSigmaFinEquiv_lt_iff (L := fun l => k l + 1) ⟨p, c⟩ ⟨p, d⟩).mp hlt with
    hp | ⟨_, hcd⟩
  · exact lt_irrefl _ hp
  · have hc : (c.val : ℝ) < d.val := by exact_mod_cast hcd
    simp only [segmentParameter_position, Complex.add_re, Complex.ofReal_re] at horder
    linarith

set_option maxHeartbeats 3200000 in
private theorem realReorder_from_decreasing (a : ℝˣ) {N : ℕ} (B : BlockShape N) (π : Blocks ℝ B)
    (t : Fin B.length → ℝ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (π i) (t i))
    (u : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hu : Antitone (fun j => (s (u j)).re))
    (hs : ∀ ij ∈ permutationInversions B.length u⁻¹,
      RealDiscreteSwapRegularDifference (t ij.1) (t ij.2) (s ij.1 - s ij.2).re) :
    ∃ T : InducedMap (permutedBlocks u⁻¹ π) (permutedParameter u⁻¹ s) π s, Function.Bijective T.1 := by
  let B₀ := permutedShape B u⁻¹
  let π₀ := permutedBlocks u⁻¹ π
  let s₀ := permutedParameter u⁻¹ s
  have hπ₀ (i : Fin B₀.length) : (π₀ i).IsIrreducibleAdmissible ∧
      ∃ v : ℝ, IsDiscreteSeriesBlock realParameterSystem (π₀ i) v :=
    ⟨(hπ ((u⁻¹)⁻¹ i)).1, t ((u⁻¹)⁻¹ i), (hπ ((u⁻¹)⁻¹ i)).2⟩
  have hs₀ : Antitone (fun i => (s₀ i).re) := by
    change Antitone (fun i : Fin B.length => (s ((u⁻¹)⁻¹ i)).re)
    rwa [inv_inv]
  obtain ⟨P, hP, hPs⟩ := regular_of_antitone realDiscreteInversionHolomorphy a π₀ s₀ u hπ₀ hs₀
  have hV : IsNormalizedValue realParameterSystem a (B := B₀) u π₀ s₀ (P.value s₀) :=
    ⟨P, hP, hPs, rfl⟩
  have hQ : IsNormalizedHolomorphicAt realParameterSystem a (B := permutedShape B₀ u) u⁻¹
      (permutedBlocks (B := B₀) u π₀) (permutedParameter (B := B₀) u s₀) := by
    change IsNormalizedHolomorphicAt realParameterSystem a (B := permutedShape B (u * u⁻¹)) u⁻¹
      (permutedBlocks (u * u⁻¹) π) (permutedParameter (u * u⁻¹) s)
    rw [mul_inv_cancel]
    exact realDiscreteOffLatticeInversion a N B π t hπ u⁻¹ s hs
  have hR := regular_of_antitone realDiscreteInversionHolomorphy a
    (permutedBlocks (B := permutedShape B₀ u) u⁻¹ (permutedBlocks (B := B₀) u π₀))
    (permutedParameter u⁻¹ (permutedParameter (B := B₀) u s₀)) u⁻¹⁻¹
    (fun i => hπ₀ (u⁻¹ (u⁻¹⁻¹ i))) (by
      change Antitone (fun i => (permutedParameter (u⁻¹ * u) s₀ i).re)
      rw [inv_mul_cancel]
      exact hs₀)
  have hbij := normalizedValue_bijective_of_inverse normalizedCocycle.1 (fun i => (hπ₀ i).1) hV hQ hR
  have hmap : ∃ T : InducedMap π₀ s₀ (permutedBlocks (u * u⁻¹) π)
        (permutedParameter (u * u⁻¹) s), Function.Bijective T.1 :=
    ⟨P.value s₀, hbij⟩
  rwa [mul_inv_cancel] at hmap

/-- A real centered pair with off-lattice endpoint differences is a quotient
of each of its decreasing fine inductions. -/
def RealCenteredPairOffLatticeQuotientStatement : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    RealCenteredPairOffLattice k x t → PairQuotient n k δ J x

set_option maxHeartbeats 3600000 in
theorem realCenteredPairOffLatticeQuotient : RealCenteredPairOffLatticeQuotientStatement := by
  intro n k δ J x t hδ hJ hx u hu
  let B := segmentShape n k
  let π := segmentBlocks k δ
  let s := segmentParameter k x
  let v (i : Fin B.length) := t ((segmentPosition k).symm i).1
  have hπ (i : Fin B.length) := hδ ((segmentPosition k).symm i).1
  obtain ⟨T, hT⟩ := realReorder_from_decreasing 1 B π v hπ u s hu (by
    intro ij hij
    exact Or.inr (crossDifference_offLattice hx
      (decreasingInverse_inversion_between_segments k x u hu hij)))
  obtain ⟨Q, hQ⟩ := segmentConcatenationQuotient refinementSurjections.1.1 n k δ J x
    (fun i => (hδ i).1.2) hJ
  exact ⟨HarishChandraPair.coefficientIntertwinersComp T Q, hQ.comp hT.surjective⟩

end Langlands.NormalizedIntertwining.Archimedean
