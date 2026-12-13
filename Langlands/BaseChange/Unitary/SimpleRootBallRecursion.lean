import Langlands.Analysis.Local.CompactOpenIndexHaarProof

/-! # Two-step recursion for simple root balls -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

section Recursion

variable {V : Type u} (K N : Set V) (C : V → V)

/-- Even balls come from the integral subgroup and odd balls from the first
congruence subgroup. Each inverse image advances two steps. -/
def ball : ℕ → Set V
  | 0 => K
  | 1 => C ⁻¹' N
  | m + 2 => C ⁻¹' ball m

lemma monotone_ball (hCK : K ⊆ C ⁻¹' N) (hN : N ⊆ K) : Monotone (ball K N C) := by
  apply monotone_nat_of_le_succ
  intro m
  induction m using Nat.twoStepInduction with
  | zero => exact hCK
  | one => exact Set.preimage_mono hN
  | more m ih _ => exact Set.preimage_mono ih

lemma exhaustive_ball (he : ∀ x, ∃ l : ℕ, C^[l] x ∈ K) (x : V) :
    ∃ m, x ∈ ball K N C m := by
  obtain ⟨l, hl⟩ := he x
  induction l generalizing x with
  | zero => exact ⟨0, hl⟩
  | succ l ih =>
    obtain ⟨m, hm⟩ := ih (C x) hl
    exact ⟨m + 2, hm⟩

/-- A factorization on the first two shells propagates by conjugation. -/
lemma on_shell (P : V → ℕ → Prop)
    (h0 : ∀ x ∈ K, P x 0)
    (h1 : ∀ x ∉ K, C x ∈ N → P x 1)
    (h2 : ∀ x, C x ∈ K → C x ∉ N → P x 2)
    (hs : ∀ x m, C x ∉ K → P (C x) m → P x (m + 2))
    (m : ℕ) (x : V) (hx : x ∈ ball K N C m)
    (hmin : ∀ j < m, x ∉ ball K N C j) : P x m := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    match m with
    | 0 => exact h0 x hx
    | 1 => exact h1 x (hmin 0 (by decide)) hx
    | 2 => exact h2 x hx (hmin 1 (by decide))
    | m + 3 =>
      apply hs x (m + 1) (hmin 2 (by omega))
      exact ih (m + 1) (by omega) (C x) hx fun j hj => hmin (j + 2) (by omega)

end Recursion

section Volume

variable {V : Type u} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [MeasurableSpace V] [BorelSpace V] [LocallyCompactSpace V]
    (μ : Measure V) [μ.IsHaarMeasure] [μ.Regular] (C : V ≃ₜ* V)

lemma measure_preimage (s : Set V) :
    μ (C ⁻¹' s) = (mulEquivHaarChar C.symm : ℝ≥0∞) * μ s := by
  have h := congrArg (fun ν : Measure V => ν s)
    (mulEquivHaarChar_smul_eq_comap μ C.symm)
  rw [show (⇑C.symm : V → V) = ⇑C.symm.toHomeomorph.toMeasurableEquiv from rfl] at h
  have he : (mulEquivHaarChar C.symm : ℝ≥0∞) * μ s =
      (μ.comap C.symm.toMeasurableEquiv) s := by
    simpa only [Measure.smul_apply, nnreal_smul_coe_apply] using h
  rw [he, C.symm.toMeasurableEquiv.measurableEmbedding.comap_apply]
  change μ (C ⁻¹' s) = μ (C.symm '' s)
  exact congrArg μ (C.toEquiv.image_symm_eq_preimage s).symm

variable (K N : Subgroup V) (r b : ℕ)

lemma volume_ball (hK : μ K = 1) (hKc : IsCompact (K : Set V))
    (hKo : IsOpen (K : Set V)) (hNo : IsOpen (N : Set V)) (hN : N ≤ K)
    (hi : N.relIndex K = r * b)
    (hc : mulEquivHaarChar C.symm = (r : ℝ≥0) ^ 2 * b) (m : ℕ) :
    MeasurableSet (ball K N C m) ∧
      μ (ball K N C m) = (r : ℝ≥0∞) ^ m * (b : ℝ≥0∞) ^ (m / 2) := by
  have hc' : (mulEquivHaarChar C.symm : ℝ≥0∞) = (r : ℝ≥0∞) ^ 2 * b := by
    rw [hc]; simp
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨hKo.measurableSet, by simpa [ball] using hK⟩
  | one =>
    have he := Haar.relIndex_mul_measure μ K N hKc hKo hNo hN
    rw [hi, Nat.cast_mul, hK] at he
    refine ⟨(hNo.preimage C.continuous).measurableSet, ?_⟩
    rw [ball, measure_preimage, hc', pow_two, mul_assoc, mul_assoc, ← mul_assoc _ _ (μ N), he]
    simp
  | more m ih _ =>
    refine ⟨ih.1.preimage C.continuous.measurable, ?_⟩
    rw [ball, measure_preimage, hc', ih.2, show (m + 2) / 2 = m / 2 + 1 by omega,
      pow_add, pow_succ (b : ℝ≥0∞)]
    ac_rfl

theorem assemble (hK : μ K = 1) (hKc : IsCompact (K : Set V))
    (hKo : IsOpen (K : Set V)) (hNo : IsOpen (N : Set V)) (hN : N ≤ K)
    (hi : N.relIndex K = r * b)
    (hc : mulEquivHaarChar C.symm = (r : ℝ≥0) ^ 2 * b)
    (hCK : (K : Set V) ⊆ C ⁻¹' (N : Set V)) (he : ∀ x, ∃ l : ℕ, C^[l] x ∈ K)
    (P : V → ℕ → Prop) (h0 : ∀ x ∈ K, P x 0)
    (h1 : ∀ x ∉ K, C x ∈ N → P x 1)
    (h2 : ∀ x, C x ∈ K → C x ∉ N → P x 2)
    (hs : ∀ x m, C x ∉ K → P (C x) m → P x (m + 2)) :
    ∃ d : V → ℕ, (∀ x, P x (d x)) ∧ ∀ m : ℕ, MeasurableSet {x | d x ≤ m} ∧
      μ {x | d x ≤ m} = (r : ℝ≥0∞) ^ m * (b : ℝ≥0∞) ^ (m / 2) := by
  classical
  have h := exhaustive_ball K N C he
  refine ⟨fun x => Nat.find (h x), fun x => on_shell K N C P h0 h1 h2 hs _ x
    (Nat.find_spec (h x)) (fun _ hj => Nat.find_min (h x) hj), fun m => ?_⟩
  have heq : {x | Nat.find (h x) ≤ m} = ball K N C m := by
    ext x
    exact ⟨fun hx => monotone_ball K N C hCK hN hx (Nat.find_spec (h x)),
      fun hx => Nat.find_min' (h x) hx⟩
  rw [heq]
  exact volume_ball μ C K N r b hK hKc hKo hNo hN hi hc m

lemma first_index (hK : μ K = 1) (hKc : IsCompact (K : Set V))
    (hKo : IsOpen (K : Set V)) (hNo : IsOpen (N : Set V)) (hN : N ≤ K)
    (hi : N.relIndex K = r * b)
    (hc : mulEquivHaarChar C.symm = (r : ℝ≥0) ^ 2 * b)
    (hCK : K ≤ N.comap C.toMonoidHom) :
    K.relIndex (N.comap C.toMonoidHom) = r := by
  have hmass := (volume_ball μ C K N r b hK hKc hKo hNo hN hi hc 1).2
  have hNc : IsCompact (N : Set V) :=
    hKc.of_isClosed_subset (N.isClosed_of_isOpen hNo) hN
  have h := Haar.relIndex_mul_measure μ (N.comap C.toMonoidHom) K
    (C.toHomeomorph.isCompact_preimage.mpr hNc) (hNo.preimage C.continuous) hKo hCK
  rw [hK, mul_one] at h
  have e : (K.relIndex (N.comap C.toMonoidHom) : ℝ≥0∞) = r := by
    rw [h]
    change μ (C ⁻¹' (N : Set V)) = r
    simpa [ball] using hmass
  exact_mod_cast e

end Volume

/-- Distinct integral residues give distinct cosets in the first ball.
Equality of the indices therefore accounts for its whole outer shell. -/
lemma cover_first {V Z : Type u} [Group V] [Group Z]
    (K L : Subgroup V) (J : Subgroup Z) (s : Z → V) (hs : s 1 = 1)
    (hL : ∀ z, s z ∈ L) (hsep : ∀ z w, (s z)⁻¹ * s w ∈ K → z⁻¹ * w ∈ J)
    (hcard : K.relIndex L = J.index) (hJ : J.index ≠ 0)
    (x : V) (hx : x ∈ L) (hxK : x ∉ K) :
    ∃ z ∉ J, (s z)⁻¹ * x ∈ K := by
  classical
  have reps : ∀ a : Z ⧸ J, ∃ z : Z, (z : Z ⧸ J) = a ∧ (z ∈ J → z = 1) := by
    intro a
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
    by_cases hz : z ∈ J
    · exact ⟨1, QuotientGroup.eq.mpr (by simpa), fun _ => rfl⟩
    · exact ⟨z, rfl, fun h => (hz h).elim⟩
  choose rep hrep hrep1 using reps
  let f : Z ⧸ J → L ⧸ K.subgroupOf L := fun a => (⟨s (rep a), hL _⟩ : L)
  have : Finite (L ⧸ K.subgroupOf L) := Nat.finite_of_card_ne_zero (hcard ▸ hJ :
    K.relIndex L ≠ 0)
  have hinj : Function.Injective f := by
    intro a b hab
    exact (hrep a).symm.trans ((QuotientGroup.eq.mpr
      (hsep _ _ ((QuotientGroup.eq (s := K.subgroupOf L)).mp hab))).trans (hrep b))
  obtain ⟨a, ha⟩ := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hinj, hcard.symm⟩).2 (⟨x, hx⟩ : L)
  have hk : (s (rep a))⁻¹ * x ∈ K := (QuotientGroup.eq (s := K.subgroupOf L)).mp ha
  refine ⟨rep a, fun hj => hxK ?_, hk⟩
  simpa [hrep1 a hj, hs] using hk

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
