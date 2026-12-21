import Langlands.Global.GeneralLinearResidualDatumOrderedPoles

/-! # Ordered regular evaluations have Speh shape -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open DatumGramContour (sourceLabels)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {b : ℕ} {s : Fin b → ℂ} {α : Type*} {L : Fin b → α}

/-- Within any one source class each exponent occurs at most once. -/
def IsRegularDatumExponent (L : Fin b → α) (s : Fin b → ℂ) : Prop :=
  Function.Injective fun i => (L i, s i)

/-- A regular family with at least `b - 1` matched unit pairs has a unit
step with the same label at every pair of consecutive indices. -/
theorem IsRegularDatumExponent.consecutive (h : IsRegularDatumExponent L s)
    (hc : b - 1 ≤ (matchedUnitPairs L s).card) (i j : Fin b) (hij : i.val + 1 = j.val) :
    L i = L j ∧ s i - s j = 1 := by
  let M := matchedUnitPairs L s
  have hb : 0 < b := by omega
  let z : Fin b := ⟨0, hb⟩
  have hz : z.val = 0 := rfl
  have htargets : M.image Prod.snd = Finset.univ.erase z := by
    have hinj : Set.InjOn Prod.snd (↑M : Set (Fin b × Fin b)) := by
      intro p hp q hq he
      obtain ⟨_, hl, hs⟩ := mem_matchedUnitPairs.mp hp
      obtain ⟨_, hl', hs'⟩ := mem_matchedUnitPairs.mp hq
      rw [he] at hl hs
      exact Prod.ext (h (Prod.ext (hl.trans hl'.symm) (sub_left_inj.mp (hs.trans hs'.symm)))) he
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      have hlt := (mem_matchedUnitPairs.mp hp).1
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, Fintype.card_fin]
      exact hc
  induction i using WellFoundedLT.induction generalizing j with
  | ind i ih =>
    have hj : j ∈ M.image Prod.snd := by
      rw [htargets]
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_univ _⟩
    obtain ⟨⟨k, l⟩, hp, he⟩ := Finset.mem_image.mp hj
    change l = j at he
    subst l
    obtain ⟨hk, hl, hs⟩ : k < j ∧ L k = L j ∧ s k - s j = 1 := mem_matchedUnitPairs.mp hp
    by_cases hki : k = i
    · subst k
      exact ⟨hl, hs⟩
    let t : Fin b := ⟨k.val + 1, by omega⟩
    obtain ⟨hl', hs'⟩ := ih k (by omega) t rfl
    have ht : t = j := h (Prod.ext (hl'.symm.trans hl) (sub_right_inj.mp (hs'.trans hs.symm)))
    have htval : t.val = k.val + 1 := rfl
    omega

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ}

theorem HasDatumPacketEvaluation.interval_of_ordered_regular
    (H : HasDatumPacketEvaluation d hd S φ s) (hr : Antitone (fun i => (s i).re))
    (h : IsRegularDatumExponent (sourceLabels S) s) :
    s = fun i => (intervalExponent b i : ℂ) :=
  eq_interval_of_unit_gaps H.sum_eq_zero fun i j hij =>
    (h.consecutive (H.ordered_pole_count hr) i j hij).2

theorem HasDatumPacketEvaluation.speh_of_ordered_regular
    (H : HasDatumPacketEvaluation d hd S φ s) (hb : 1 < b)
    (hr : Antitone (fun i => (s i).re)) (h : IsRegularDatumExponent (sourceLabels S) s) :
    HasResidualSpehShape F d (datumNormTwists F S s) :=
  H.speh_of_interval hb (Equiv.refl _) (H.interval_of_ordered_regular hr h)

theorem HasDatumPacketEvaluation.speh_of_strictAnti
    (H : HasDatumPacketEvaluation d hd S φ s) (hb : 1 < b)
    (hr : StrictAnti (fun i => (s i).re)) : HasResidualSpehShape F d (datumNormTwists F S s) :=
  H.speh_of_ordered_regular hb hr.antitone fun _ _ he =>
    hr.injective (congrArg Complex.re (congrArg Prod.snd he))

open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

/-- For the residual assertion it suffices to treat an ascent in real parts
or two identical labelled exponents in the detecting packet. -/
theorem residualSpehDatum_of_ascent_or_repetition
    (h : ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
      (a b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization K (d i)) (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i))
      (φ : AdelicGL K (a + 1) → ℂ) (s : Fin b → ℂ),
      (∀ i j, d i = d j) → (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
      HasDatumPacketEvaluation d hd S φ s → HasHigherMatchingSupport (sourceLabels S) s →
      ((∃ i j, i < j ∧ (s i).re < (s j).re) ∨
       (∃ i j, i < j ∧ sourceLabels S i = sourceLabels S j ∧ s i = s j)) →
      HasResidualSpehShape K d (datumNormTwists K S s)) : GeneralLinearResidualSpehDatumStatement := by
  apply residualSpehDatum_of_higherMatchingSupport
  intro K _ _ _ a b d hd S Q φ s heq hQ H hm
  by_cases ha : ∃ i j, i < j ∧ (s i).re < (s j).re
  · exact h K a b d hd S Q φ s heq hQ H hm (Or.inl ha)
  by_cases hr : ∃ i j, i < j ∧ sourceLabels S i = sourceLabels S j ∧ s i = s j
  · exact h K a b d hd S Q φ s heq hQ H hm (Or.inr hr)
  apply H.speh_of_ordered_regular (by have := hm.1; omega)
  · intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    exact le_of_not_gt fun hlt => ha ⟨i, j, hij, hlt⟩
  · intro i j hij
    obtain ⟨hl, hs⟩ := Prod.mk.inj hij
    rcases lt_trichotomy i j with hlt | h' | hlt
    · exact (hr ⟨i, j, hlt, hl, hs⟩).elim
    · exact h'
    · exact (hr ⟨j, i, hlt, hl.symm, hs.symm⟩).elim

end Langlands.Global.GeneralLinearResidual
