import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentOppositeQuotients
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesNormalizedNonvanishing
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointPairImage

/-! # The pair irreducibility criterion from decreasing fine quotients -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open private realizes_centered_segmentReversal from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalImage
open private segmentReversal_nonnegativeInversions from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointPairImage
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For a pair with unseparated endpoints, the decreasing fine induction surjects
onto the product of the centered segment quotients. -/
def CenteredSegmentPairQuotientFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block F (n i + 1))
    (J : Blocks F (segmentBlockShape n k)) (x : Fin 2 → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    ¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2) →
    ∀ (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
      Antitone (fun j => (segmentParameter k x (u j)).re) →
      ∃ A : InducedMap (permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ))
          (permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x)) J x,
        Function.Surjective A.1

private theorem segmentOwner_reversal {m : ℕ} (k : Fin m → ℕ)
    (j : Fin (∑ i, (k i + 1))) :
    ((segmentPosition k).symm (segmentReversal k j)).1 = ((segmentPosition k).symm j).1 := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective j
  simp only [segmentReversal_position, Equiv.symm_apply_apply]

private theorem segmentParameter_reflection {m : ℕ} (k : Fin m → ℕ) (x : Fin m → ℂ)
    (j : Fin (∑ i, (k i + 1))) :
    segmentParameter k (fun i => -star (x i)) (segmentReversal k j) = -star (segmentParameter k x j) := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective j
  rw [segmentReversal_position, segmentParameter_position, segmentParameter_position]
  simp only [star_add, Complex.star_def, Complex.conj_ofReal]
  have hrev : (c.rev.val : ℝ) + (c.val : ℝ) = k i := by
    exact_mod_cast (show c.rev.val + c.val = k i by
      change k i + 1 - (c.val + 1) + c.val = k i
      have := c.isLt
      omega)
  have hshift : (k i : ℝ) / 2 - (c.rev.val : ℝ) = -((k i : ℝ) / 2 - c.val) := by
    linarith
  rw [hshift, Complex.ofReal_neg, neg_add]

variable {F : Type} [RCLike F]

private theorem surjection_of_heq {N : ℕ} {B B' C : BlockShape N}
    {δ : Blocks F B} {δ' : Blocks F B'} {J : Blocks F C}
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} {x : Fin C.length → ℂ}
    (hB : B = B') (hδ : HEq δ δ') (hs : HEq s s')
    (h : ∃ A : InducedMap δ s J x, Function.Surjective A.1) :
    ∃ A : InducedMap δ' s' J x, Function.Surjective A.1 := by
  subst B'
  cases hδ
  cases hs
  exact h

variable [MeasurableSpace F] {S : ParameterSystem F}

set_option maxHeartbeats 2400000 in
private theorem endpointPair_of_quotient
    (hOpp : CenteredSegmentOppositeQuotientsFor F S) (hQ : CenteredSegmentPairQuotientFor F S)
    (hR : DiscreteSeriesSegmentRealizationFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hNV : DiscreteSeriesNormalizedNonvanishingFor F S) :
    DiscreteSeriesEndpointPairIrreducibilityFor F S := by
  intro n k δ J x hδ hJ hx N hN
  subst N
  let B := segmentShape n k
  let π := segmentBlocks (n := n) k δ
  let s := segmentParameter k x
  let u := Tuple.sort (fun j => -(s j).re)
  let C := permutedShape B u⁻¹
  let π₀ := permutedBlocks (B := B) u⁻¹ π
  let s₀ := permutedParameter (B := B) u⁻¹ s
  have hu : Antitone (fun j => (s (u j)).re) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun j => -(s j).re) hij)
  have hπ (j : Fin B.length) := hδ ((segmentPosition k).symm j).1
  have hπ₀ (j : Fin C.length) := hπ ((u⁻¹)⁻¹ j)
  have hnz : Nontrivial (inducedKFinite J x) := by
    let a : Fˣ := 1
    let w := segmentReversal k
    obtain ⟨D, hD⟩ := exists_normalizedValue_of_nonnegativeInversions hH (B := B) a π hπ w s
      (segmentReversal_nonnegativeInversions k x)
    obtain ⟨E, _, hED⟩ := realizes_centered_segmentReversal hR a n k δ hδ J hJ x
    by_contra hnz
    have hsub : Subsingleton (inducedKFinite J x) := not_nontrivial_iff_subsingleton.mp hnz
    have hzero : E.1 = 0 := LinearMap.ext fun f => by rw [hsub.elim f 0]; simp
    have hDzero : LinearMap.range D.1 = ⊥ := by rw [← hED D hD, hzero, LinearMap.range_zero]
    exact hNV a _ B π hπ w s D hD (Subtype.ext (LinearMap.range_eq_bot.mp hDzero))
  refine hOpp 2 n k δ J x hδ hJ C π₀ s₀ hπ₀ ?_ hnz (hQ n k δ J x hδ hJ hx u hu) ?_
  · intro i j hij
    change (s ((u⁻¹)⁻¹ j)).re ≤ (s ((u⁻¹)⁻¹ i)).re
    rw [inv_inv]
    exact hu hij
  let xDual : Fin 2 → ℂ := fun i => -star (x i)
  let uDual := segmentReversal k * u * Fin.revPerm
  have hxDual : ¬ SegmentEndpointsSeparated ((xDual 0).re - (k 0 : ℝ) / 2)
      ((xDual 0).re + (k 0 : ℝ) / 2) ((xDual 1).re - (k 1 : ℝ) / 2)
      ((xDual 1).re + (k 1 : ℝ) / 2) := by
    simp only [xDual, Complex.neg_re, Complex.star_def, Complex.conj_re,
      SegmentEndpointsSeparated] at hx ⊢
    rintro (⟨hl, hh⟩ | ⟨hl, hh⟩)
    · exact hx (Or.inr ⟨by linarith, by linarith⟩)
    · exact hx (Or.inl ⟨by linarith, by linarith⟩)
  have hpar (j : Fin C.length) : segmentParameter k xDual (uDual j) =
      -star (s (u (Fin.revPerm j))) := segmentParameter_reflection k x _
  have huDual : Antitone (fun j => (segmentParameter k xDual (uDual j)).re) := by
    intro i j hij
    simp only [hpar, Complex.neg_re, Complex.star_def, Complex.conj_re]
    exact neg_le_neg (hu (Fin.rev_anti hij))
  have howner (j : Fin C.length) : ((segmentPosition k).symm ((uDual⁻¹)⁻¹ j)).1 =
      ((segmentPosition k).symm ((u⁻¹)⁻¹ (Fin.revPerm⁻¹ j))).1 := by
    simp only [inv_inv]
    exact segmentOwner_reversal k (u (Fin.revPerm j))
  apply surjection_of_heq (B := permutedShape B uDual⁻¹)
    (δ := permutedBlocks (B := B) uDual⁻¹ π)
    (s := permutedParameter (B := B) uDual⁻¹ (segmentParameter k xDual))
  · exact BlockShape.ext_of_size rfl fun j => congrArg (fun i => n i + 1) (howner j)
  · refine Function.hfunext rfl fun j j' hj => ?_
    obtain rfl := eq_of_heq hj
    change HEq (δ ((segmentPosition k).symm ((uDual⁻¹)⁻¹ j)).1)
      (δ ((segmentPosition k).symm ((u⁻¹)⁻¹ (Fin.revPerm⁻¹ j))).1)
    rw [howner]
  · apply heq_of_eq
    funext j
    simp only [permutedParameter, inv_inv, s₀]
    exact hpar j
  · exact hQ n k δ J xDual hδ hJ hxDual uDual huDual

/-- The decreasing fine quotient criterion implies the unseparated endpoint
irreducibility criterion over both archimedean fields. -/
def CenteredSegmentPairQuotientReductionStatement : Prop :=
  (CenteredSegmentPairQuotientFor ℝ realParameterSystem →
    DiscreteSeriesEndpointPairIrreducibilityFor ℝ realParameterSystem) ∧
  (CenteredSegmentPairQuotientFor ℂ complexParameterSystem →
    DiscreteSeriesEndpointPairIrreducibilityFor ℂ complexParameterSystem)

theorem centeredSegmentPairQuotientReduction : CenteredSegmentPairQuotientReductionStatement :=
  ⟨fun hQ => endpointPair_of_quotient centeredSegmentOppositeQuotients.1 hQ
      realDiscreteSeriesSegmentRealization realDiscreteInversionHolomorphy
      discreteSeriesNormalizedNonvanishing.1,
    fun hQ => endpointPair_of_quotient centeredSegmentOppositeQuotients.2 hQ
      complexDiscreteSeriesSegmentRealization discreteSeriesInversionHalfPlane.1
      discreteSeriesNormalizedNonvanishing.2⟩

end Langlands.NormalizedIntertwining.Archimedean
