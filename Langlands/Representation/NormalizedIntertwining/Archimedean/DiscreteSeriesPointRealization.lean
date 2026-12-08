import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRestrictedValue
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointTransport
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernelProof
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

/-!
# Realization of the discrete series segment reversal

Tempered holomorphy and nonvanishing give the Langlands quotient image
needed for each inner reversal, as well as regularity of the full
operator along the affine family of segment parameters.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] [MeasurableSpace F] {N m : ℕ}

set_option maxHeartbeats 2600000 in
private def ReversalRealized (S : ParameterSystem F) (a : Fˣ) (C D : BlockShape N) (J : Blocks F C)
    (ρ : Blocks F D) (θ : (Fin C.length → ℂ) → Fin D.length → ℂ)
    (w : Equiv.Perm (Fin D.length)) : Prop :=
  let θ' := fun t => permutedParameter (B := D) w (θ t)
  let ρ' := permutedBlocks (B := D) w ρ
  let H := IsRestrictedPresentation (IsNormalizedPresentation (B := D) S a w ρ) θ
  (∀ t, IsHolomorphicAt H t) ∧
    ∃ E : ∀ t, InducedMap (B := C) J t ρ' (θ' t),
      (∃ e : CompactChart F C →ₗ[ℂ] CompactChart F (permutedShape D w),
        ∀ t (f : inducedKFinite J t), compactRestriction ((E t).val f) = e (compactRestriction f)) ∧
      (∀ t, Function.Injective (E t).val) ∧
      (∀ t A, IsValueAt H t A → LinearMap.range (E t).val = LinearMap.range A.val)

private theorem reversalRealized_transport {S : ParameterSystem F} {a : Fˣ} {C D D' : BlockShape N}
    {J : Blocks F C} {ρ : Blocks F D} {ρ' : Blocks F D'}
    {θ : (Fin C.length → ℂ) → Fin D.length → ℂ} {θ' : (Fin C.length → ℂ) → Fin D'.length → ℂ}
    {w : Equiv.Perm (Fin D.length)} {w' : Equiv.Perm (Fin D'.length)}
    (hD : D = D') (hρ : HEq ρ ρ') (hθ : HEq θ θ') (hw : HEq w w')
    (h : ReversalRealized S a C D J ρ θ w) : ReversalRealized S a C D' J ρ' θ' w' := by
  subst D'
  cases eq_of_heq hρ
  cases eq_of_heq hθ
  cases eq_of_heq hw
  exact h

private theorem quotientOffsets_fineParameter (n k : Fin m → ℕ) (x : Fin m → ℝ) (s : Fin m → ℂ) :
    segmentFineParameter n k s (fun j => (segmentQuotientOffsets k x j.1 j.2 : ℂ)) =
      segmentParameter k (fun i => s i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)) := by
  funext j
  let q := (segmentPosition k).symm j
  change s q.1 + ((x q.1 + (k q.1 : ℝ) - (q.2 : ℕ) : ℝ) : ℂ) =
    (((k q.1 : ℝ) / 2 - (q.2 : ℕ) : ℝ) : ℂ) + (s q.1 + ((x q.1 + (k q.1 : ℝ) / 2 : ℝ) : ℂ))
  push_cast
  ring

set_option maxHeartbeats 4400000 in
private theorem reversal_realized_in_segment_order {S : ParameterSystem F}
    (hS : ∀ δ, S.IsDiscrete δ → S.exponentRe δ = 0)
    (hT : TemperedHolomorphyFor F S) (hK : ReverseInducedKernelFor F S)
    (hImage : DiscreteSeriesReversalImageFor F S) (hValue : DiscreteSeriesRestrictedValueFor F S)
    (a : Fˣ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t)
    (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) :
    ReversalRealized S a (segmentBlockShape n k) (segmentShape n k) J (segmentBlocks k π)
      (fun s => segmentFineParameter n k s (fun j => (segmentQuotientOffsets k x j.1 j.2 : ℂ)))
      (segmentReversal k) := by
  let D := segmentShape n k
  let w := segmentReversal k
  let ρ := segmentBlocks k π
  let θ (s : Fin m → ℂ) := segmentFineParameter n k s
    (fun j => (segmentQuotientOffsets k x j.1 j.2 : ℂ))
  have hρ (j : Fin D.length) : (ρ j).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (ρ j) t :=
    hπ ((segmentPosition k).symm j).1
  have htemp (j : Fin D.length) : (ρ j).IsIrreducibleAdmissible ∧ IsTemperedBlock S (ρ j) :=
    ⟨(hρ j).1, isTemperedBlock_of_isDiscreteSeriesBlock hS (hρ j).2.choose_spec⟩
  have hθ : Differentiable ℂ θ := by
    exact differentiable_pi.2 fun j => (differentiable_apply ((segmentPosition k).symm j).1).add
      (differentiable_const _)
  have hFull (s : Fin m → ℂ) : IsNormalizedHolomorphicAt (B := D) S a w ρ (θ s) := by
    refine (hT a _ D ρ htemp w (θ s) (fun p hp => ?_)).1
    change 0 ≤ (segmentFineParameter n k s (fun j => (segmentQuotientOffsets k x j.1 j.2 : ℂ)) p.1 -
      segmentFineParameter n k s (fun j => (segmentQuotientOffsets k x j.1 j.2 : ℂ)) p.2).re
    rw [quotientOffsets_fineParameter]
    exact zero_le_one.trans (segmentParameter_reversal_gap k _ p hp)
  obtain ⟨E, e, hE, hChart, hRange⟩ := hImage (langlandsQuotientImageFor_of hS hT hK) a m n k π hπ x J hJ
  refine ⟨?_, E, ⟨e, hChart⟩, hE, ?_⟩
  · intro s
    obtain ⟨P, hP, hPreg⟩ := hFull s
    obtain ⟨Q, hQ, hQreg, _⟩ := exists_restricted_regular (IsNormalizedPresentation (B := D) S a w ρ)
      θ hθ P hP s hPreg
    exact ⟨Q, hQ, hQreg⟩
  · intro s A hA
    obtain ⟨Q, hQ, hQreg, rfl⟩ := hA
    obtain ⟨P, hP, hPreg⟩ := hFull s
    have hEq : Q.value s = P.value (θ s) :=
      hValue a _ D ρ hρ w (Fin m) θ P Q hθ hP hQ s hPreg hQreg
    rw [hEq]
    exact hRange s P hP hPreg

set_option maxHeartbeats 4800000 in
theorem discreteSeriesSegmentRealizationFor_of_tempered {S : ParameterSystem F}
    (hS : ∀ δ, S.IsDiscrete δ → S.exponentRe δ = 0)
    (hT : TemperedHolomorphyFor F S) (hK : ReverseInducedKernelFor F S)
    (hImage : DiscreteSeriesReversalImageFor F S) (hValue : DiscreteSeriesRestrictedValueFor F S) :
    DiscreteSeriesSegmentRealizationFor F S := by
  intro a m n k π hπ x J hJ w' μ D C w π' lam' D₂ ρ lam D₃ wρ wlam H₂
  let θ (s : Fin m → ℂ) := segmentFineParameter n k s
    (fun j => (segmentQuotientOffsets k x j.1 j.2 : ℂ))
  have hD : D₂ = D := permutedShape_reverse D w'⁻¹
  have hρ : HEq ρ (segmentBlocks k π) := permutedBlocks_reverse_heq D w'⁻¹ (segmentBlocks k π)
  have hθ (s : Fin m → ℂ) : lam s = θ s :=
    (eq_of_heq (permutedParameter_reverse_heq D w'⁻¹ (segmentParameter k (μ s)))).trans
      (quotientOffsets_fineParameter n k x s).symm
  exact reversalRealized_transport hD.symm hρ.symm (heq_of_eq (funext hθ)).symm HEq.rfl
    (reversal_realized_in_segment_order hS hT hK hImage hValue a n k π hπ x J hJ)

/-- The realization of the discrete series reversal diagram follows from
tempered holomorphy and nonvanishing over the two archimedean fields. -/
def DiscreteSeriesSegmentRealizationReductionStatement : Prop :=
  TemperedHolomorphyStatement → DiscreteSeriesSegmentRealizationStatement

theorem discreteSeriesSegmentRealizationReduction : DiscreteSeriesSegmentRealizationReductionStatement := by
  intro hT
  exact ⟨discreteSeriesSegmentRealizationFor_of_tempered (fun _ hd => hd.1) hT.1 reverseInducedKernel.1
      discreteSeriesReversalImage.1 discreteSeriesRestrictedValue.1,
    discreteSeriesSegmentRealizationFor_of_tempered (fun _ hd => hd) hT.2 reverseInducedKernel.2
      discreteSeriesReversalImage.2 discreteSeriesRestrictedValue.2⟩

end Langlands.NormalizedIntertwining.Archimedean
