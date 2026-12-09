import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentExchangeRegularity

/-! # Range comparison for exchanging a band with a decreasing segment -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private exchangeAdjacentIntervals_inv from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentExchangeRegularity

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Local range comparisons for the successive singleton exchanges, in order
from the right end of the band. -/
def BandSegmentLocalRangeAt (S : ParameterSystem F) {N : ℕ} {B : BlockShape N}
    (a : Fˣ) (π : Blocks F B) (start left right : ℕ) (h : start + left + right ≤ B.length)
    (t : Fin B.length → ℂ) : Prop :=
  ∀ j, (hj : j < left) →
    let tail := exchangeAdjacentIntervals (start + (j + 1)) (left - (j + 1)) right
      (by omega : start + (j + 1) + (left - (j + 1)) + right ≤ B.length)
    AdjacentSegmentLocalRangeAt S a (B := permutedShape B tail) (permutedBlocks tail π)
      (start + j) right (by change start + j + 1 + right ≤ B.length; omega)
      (permutedParameter (B := B) tail t)

private theorem exchangeAdjacentIntervals_empty {r : ℕ} (start left right : ℕ)
    (h : start + left + right ≤ r) (hleft : left = 0) :
    exchangeAdjacentIntervals start left right h = 1 := by
  ext i
  change (exchangeAdjacentIntervals start left right h i).val = i.val
  rw [exchangeAdjacentIntervals_apply_val]
  split_ifs <;> omega

private theorem exchangeAdjacentIntervals_tail_split {r : ℕ} (start left right j : ℕ)
    (h : start + (left + 1) + right ≤ r) (hj : j < left) :
    exchangeAdjacentIntervals (start + (j + 1)) (left + 1 - (j + 1)) right (by omega : _ ≤ r) =
      exchangeAdjacentIntervals (start + (j + 1)) (left - (j + 1)) right (by omega) *
        exchangeAdjacentIntervals (start + left) 1 right (by omega) := by
  ext i
  change (exchangeAdjacentIntervals (start + (j + 1)) (left + 1 - (j + 1)) right
      (by omega : _ ≤ r) i).val =
    (exchangeAdjacentIntervals (start + (j + 1)) (left - (j + 1)) right (by omega)
      (exchangeAdjacentIntervals (start + left) 1 right (by omega) i)).val
  rw [exchangeAdjacentIntervals_apply_val, exchangeAdjacentIntervals_apply_val,
    exchangeAdjacentIntervals_apply_val]
  split_ifs <;> omega

private theorem intervalExchangeOrder_split {N : ℕ} {B : BlockShape N}
    (start left right : ℕ) (h : start + (left + 1) + right ≤ B.length)
    (t : Fin B.length → ℂ) (ht : IntervalExchangeOrder start (left + 1) right t) :
    IntervalExchangeOrder (start + left) 1 right t ∧
      IntervalExchangeOrder start left right
        (permutedParameter (B := B) (exchangeAdjacentIntervals (start + left) 1 right (by omega)) t) := by
  let σ₁ := exchangeAdjacentIntervals (start + left) 1 right
    (by omega : start + left + 1 + right ≤ B.length)
  have hright (i : Fin B.length) (hi : start + left ≤ i.val)
      (hi' : i.val < start + left + right) : (σ₁⁻¹ i).val = i.val + 1 := by
    dsimp only [σ₁]
    rw [exchangeAdjacentIntervals_inv, exchangeAdjacentIntervals_apply_val, ite_eq_left ⟨hi, hi'⟩]
  have hband (i : Fin B.length) (hi : i.val < start + left) : (σ₁⁻¹ i).val = i.val := by
    dsimp only [σ₁]
    rw [exchangeAdjacentIntervals_inv, exchangeAdjacentIntervals_apply_val,
      ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j hi hj hij
    exact ht.1 i j (by omega) (by omega) hij
  · intro i j hi hi' hj hj'
    exact ht.2 i j (by omega) (by omega) (by omega) (by omega)
  · intro i j hi hj hij
    change (t (σ₁⁻¹ j)).re ≤ (t (σ₁⁻¹ i)).re
    have hij' : i.val < j.val := hij
    have hi₁ := hright i hi (by omega)
    have hj₁ := hright j (by omega) hj
    exact ht.1 _ _ (by omega) (by omega)
      (show (σ₁⁻¹ i).val < (σ₁⁻¹ j).val by omega)
  · intro i j hi hi' hj hj'
    change (t (σ₁⁻¹ j)).re ≤ (t (σ₁⁻¹ i)).re
    have hi₁ := hband i hi'
    have hj₁ := hright j hj hj'
    exact ht.2 _ _ (by omega) (by omega) (by omega) (by omega)

section Values

variable {N : ℕ} {B : BlockShape N} {a : Fˣ} {π : Blocks F B} {t : Fin B.length → ℂ}

private theorem normalizedValue_comp_apply_of_perm_eq
    {u v w : Equiv.Perm (Fin B.length)} (hw : v * u = w)
    (hcoc : NormalizedCocycleAt S a u v π)
    {A : InducedMap π t (permutedBlocks u π) (permutedParameter u t)}
    {D : InducedMap (permutedBlocks u π) (permutedParameter u t)
      (permutedBlocks (B := permutedShape B u) v (permutedBlocks u π))
      (permutedParameter (B := permutedShape B u) v (permutedParameter u t))}
    {E : InducedMap π t (permutedBlocks w π) (permutedParameter w t)}
    (hA : IsNormalizedValue S a u π t A)
    (hD : IsNormalizedValue S a (B := permutedShape B u) v (permutedBlocks u π)
      (permutedParameter u t) D)
    (hE : IsNormalizedValue S a w π t E) (f : inducedKFinite π t) :
    (E.val f : GeneralLinear N F → ℂ) = D.val (A.val f) := by
  subst w
  exact congrArg Subtype.val (LinearMap.congr_fun (normalizedValue_compAt hcoc t hA hD hE) f)

private theorem normalizedValue_postcompose_range
    {u v w : Equiv.Perm (Fin B.length)} (h : u = v) {X Y : Type}
    (f : X → inducedKFinite (permutedBlocks u π) (permutedParameter u t))
    (g : Y → inducedKFinite (permutedBlocks v π) (permutedParameter v t))
    {D : InducedMap (permutedBlocks v π) (permutedParameter v t)
      (permutedBlocks (B := permutedShape B v) w (permutedBlocks v π))
      (permutedParameter (B := permutedShape B v) w (permutedParameter v t))}
    (hD : IsNormalizedValue S a (B := permutedShape B v) w (permutedBlocks v π)
      (permutedParameter v t) D)
    (hfg : Set.range (fun x => (f x : GeneralLinear N F → ℂ)) =
      Set.range (fun y => (g y : GeneralLinear N F → ℂ))) :
    ∃ C, IsNormalizedValue S a (B := permutedShape B u) w (permutedBlocks u π)
      (permutedParameter u t) C ∧
      Set.range (fun x => (C.val (f x) : GeneralLinear N F → ℂ)) =
        Set.range (fun y => (D.val (g y) : GeneralLinear N F → ℂ)) := by
  subst v
  have hr : Set.range f = Set.range g :=
    (Set.image_eq_image Subtype.coe_injective).mp (by
      simpa only [← Set.range_comp'] using hfg)
  refine ⟨D, hD, ?_⟩
  simp only [Set.range_comp', hr]

end Values

/-- Exchanging a left band with a right segment carries the image of the
initial right reversal onto the image of the reversal at its new position. -/
def DiscreteSeriesOrderedBandSegmentExchangeFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (start left right : ℕ) (h : start + left + right ≤ B.length) (t : Fin B.length → ℂ),
    IntervalExchangeOrder start left right t →
    BandSegmentLocalRangeAt S a π start left right h t →
    let ρ := reverseInterval (start + left) right h
    let σ := exchangeAdjacentIntervals start left right h
    let W := reverseInterval start right (by omega : start + right ≤ B.length)
    ∀ (A : InducedMap π t (permutedBlocks ρ π) (permutedParameter ρ t))
      (D : InducedMap (permutedBlocks ρ π) (permutedParameter ρ t)
        (permutedBlocks (B := permutedShape B ρ) σ (permutedBlocks ρ π))
        (permutedParameter (B := permutedShape B ρ) σ (permutedParameter ρ t)))
      (V : InducedMap (permutedBlocks σ π) (permutedParameter σ t)
        (permutedBlocks (B := permutedShape B σ) W (permutedBlocks σ π))
        (permutedParameter (B := permutedShape B σ) W (permutedParameter σ t))),
      IsNormalizedValue S a ρ π t A →
      IsNormalizedValue S a (B := permutedShape B ρ) σ (permutedBlocks ρ π) (permutedParameter ρ t) D →
      IsNormalizedValue S a (B := permutedShape B σ) W (permutedBlocks σ π) (permutedParameter σ t) V →
      Set.range (fun f => (D.val (A.val f) : GeneralLinear N F → ℂ)) = inducedFunctionRange V

set_option maxHeartbeats 9000000 in
private theorem orderedBandSegmentExchange_of_adjacent
    (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hH : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hX : DiscreteSeriesOrderedAdjacentSegmentExchangeFor F S) :
    DiscreteSeriesOrderedBandSegmentExchangeFor F S := by
  intro a N B π hπ start left
  induction left generalizing B with
  | zero =>
    intro right h t ht hlocal ρ σ W A D V hA hD hV
    have hbase (u : Equiv.Perm (Fin B.length)) (hu : u = 1)
        (E : InducedMap (permutedBlocks ρ π) (permutedParameter ρ t)
          (permutedBlocks (B := permutedShape B ρ) u (permutedBlocks ρ π))
          (permutedParameter (B := permutedShape B ρ) u (permutedParameter ρ t)))
        (Q : InducedMap (permutedBlocks u π) (permutedParameter u t)
          (permutedBlocks (B := permutedShape B u) W (permutedBlocks u π))
          (permutedParameter (B := permutedShape B u) W (permutedParameter u t)))
        (hE : IsNormalizedValue S a (B := permutedShape B ρ) u (permutedBlocks ρ π)
          (permutedParameter ρ t) E)
        (hQ : IsNormalizedValue S a (B := permutedShape B u) W (permutedBlocks u π)
          (permutedParameter u t) Q) :
        Set.range (fun f => (E.val (A.val f) : GeneralLinear N F → ℂ)) = inducedFunctionRange Q := by
      subst u
      have hQ' : IsNormalizedValue S a ρ π t Q := hQ
      have hpoint := normalizedValue_comp_apply_of_perm_eq (one_mul ρ) (hC a N B π hπ ρ 1)
        hA hE hQ'
      exact congrArg Set.range (funext fun f => (hpoint f).symm)
    exact hbase σ (exchangeAdjacentIntervals_empty start 0 right h rfl) D V hD hV
  | succ left ih =>
    intro right h t ht hlocal ρ σ W A D V hA hD hV
    let h₁ : start + left + 1 + right ≤ B.length := by omega
    let h₂ : start + left + right ≤ B.length := by omega
    let σ₁ := exchangeAdjacentIntervals (start + left) 1 right h₁
    let σ₂ := exchangeAdjacentIntervals start left right h₂
    let ρ₁ := reverseInterval (start + left) right h₂
    let B₁ := permutedShape B σ₁
    let π₁ := permutedBlocks σ₁ π
    let t₁ := permutedParameter (B := B) σ₁ t
    have hπ₁ i := hπ (σ₁⁻¹ i)
    have hσ : σ = σ₂ * σ₁ := exchangeAdjacentIntervals_split start left right h
    have hρ₁ : ρ₁ * σ₁ = σ₁ * ρ := exchangeAdjacentIntervals_reversal (start + left) 1 right h₁
    obtain ⟨ht₁, ht₂⟩ := intervalExchangeOrder_split (B := B) start left right h t ht
    let localAt (j : ℕ) (hj : j < left + 1) (u : Equiv.Perm (Fin B.length)) :=
      AdjacentSegmentLocalRangeAt S a (B := permutedShape B u) (permutedBlocks u π)
        (start + j) right (by change start + j + 1 + right ≤ B.length; omega)
        (permutedParameter (B := B) u t)
    have hl₁ : AdjacentSegmentLocalRangeAt S a π (start + left) right h₁ t := by
      let tail := exchangeAdjacentIntervals (start + (left + 1)) (left + 1 - (left + 1)) right
        (by omega : _ ≤ B.length)
      have hh : localAt left (by omega) tail := hlocal left (by omega)
      have htail : tail = 1 := exchangeAdjacentIntervals_empty _ _ _ _ (Nat.sub_self _)
      rw [htail] at hh
      exact hh
    have hl₂ : BandSegmentLocalRangeAt S a (B := B₁) π₁ start left right h₂ t₁ := by
      intro j hj tail
      let tailB : Equiv.Perm (Fin B.length) := tail
      let tail' := exchangeAdjacentIntervals (start + (j + 1)) (left + 1 - (j + 1)) right
        (by omega : _ ≤ B.length)
      have hh : localAt j (by omega) tail' := hlocal j (by omega)
      change localAt j (by omega) (tailB * σ₁)
      have htail : tail' = tailB * σ₁ := exchangeAdjacentIntervals_tail_split start left right j h hj
      rwa [← htail]
    obtain ⟨_, _, hiD₁, hiV₁⟩ := intervalExchange_inversion_nonneg (B := B)
      (start + left) 1 right h₁ t ht₁
    obtain ⟨_, _, hiD₂, _⟩ := intervalExchange_inversion_nonneg (B := B₁)
      start left right h₂ t₁ ht₂
    let reg {n : ℕ} {C : BlockShape n} := exists_normalizedValue_of_nonnegativeInversions hH (B := C) a
    obtain ⟨D₁, hD₁⟩ := reg (permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i))
      σ₁ (permutedParameter ρ t) hiD₁
    obtain ⟨V₁, hV₁⟩ := reg π₁ hπ₁ ρ₁ t₁ hiV₁
    obtain ⟨D₂, hD₂⟩ := reg (permutedBlocks (B := B₁) ρ₁ π₁) (fun i => hπ₁ (ρ₁⁻¹ i))
      σ₂ (permutedParameter (B := B₁) ρ₁ t₁) hiD₂
    have hfirst := hX a N B π hπ (start + left) right h₁ t ht₁ hl₁ A D₁ V₁ hA hD₁ hV₁
    obtain ⟨E₂, hE₂, hmiddle⟩ := normalizedValue_postcompose_range (π := π) (t := t) hρ₁.symm
      (fun f => D₁.val (A.val f)) V₁.val hD₂ hfirst
    have hlast (u : Equiv.Perm (Fin B.length)) (hu : σ = u) :
        ∃ V₂, IsNormalizedValue S a (B := permutedShape B u) W (permutedBlocks u π)
          (permutedParameter u t) V₂ ∧ inducedFunctionRange V₂ = inducedFunctionRange V := by
      subst u
      exact ⟨V, hV, rfl⟩
    obtain ⟨V₂, hV₂, hVV⟩ := hlast (σ₂ * σ₁) hσ
    have hrest := ih B₁ π₁ hπ₁ right h₂ t₁ ht₂ hl₂ V₁ D₂ V₂ hV₁ hD₂ hV₂
    have hcoc := hC a N (permutedShape B ρ) (permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i)) σ₁ σ₂
    have hpoint (f : inducedKFinite π t) :
        (D.val (A.val f) : GeneralLinear N F → ℂ) = E₂.val (D₁.val (A.val f)) :=
      normalizedValue_comp_apply_of_perm_eq
        (B := permutedShape B ρ) (π := permutedBlocks ρ π) (t := permutedParameter ρ t)
        (u := σ₁) (v := σ₂) (w := σ) (A := D₁) (D := E₂) (E := D)
        hσ.symm hcoc hD₁ hE₂ hD (A.val f)
    calc
      _ = Set.range (fun f => (E₂.val (D₁.val (A.val f)) : GeneralLinear N F → ℂ)) :=
        congrArg Set.range (funext hpoint)
      _ = Set.range (fun f => (D₂.val (V₁.val f) : GeneralLinear N F → ℂ)) := hmiddle
      _ = inducedFunctionRange V₂ := hrest
      _ = inducedFunctionRange V := hVV

/-- The band exchange range comparison over both archimedean fields. -/
def DiscreteSeriesOrderedBandSegmentExchangeStatement : Prop :=
  DiscreteSeriesOrderedBandSegmentExchangeFor ℝ realParameterSystem ∧
    DiscreteSeriesOrderedBandSegmentExchangeFor ℂ complexParameterSystem

theorem discreteSeriesOrderedBandSegmentExchange : DiscreteSeriesOrderedBandSegmentExchangeStatement :=
  ⟨orderedBandSegmentExchange_of_adjacent realDiscreteSeriesNormalizedCocycle
      realDiscreteInversionHolomorphy discreteSeriesOrderedAdjacentSegmentExchange.1,
    orderedBandSegmentExchange_of_adjacent ComplexAdjacent.discreteSeriesNormalizedCocycle_complex
      discreteSeriesInversionHalfPlane.1 discreteSeriesOrderedAdjacentSegmentExchange.2⟩

end Langlands.NormalizedIntertwining.Archimedean
