import Langlands.Global.GeneralLinearResidualDatumOrderedRegular

/-! # A multiplicity bound for the difference of the unit and equality counts -/
noncomputable section
open NumberField
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Global.GeneralLinearResidual
variable {α β : Type*} {b : ℕ} {L : Fin b → α} {s : Fin b → ℂ}

/-- Increasing pairs with identical labels and exponents. -/
def matchedEqualPairs (L : Fin b → α) (s : Fin b → ℂ) : Finset (Fin b × Fin b) :=
  (dominantPairs L).filter fun p => s p.1 = s p.2

@[simp] theorem mem_matchedEqualPairs {p : Fin b × Fin b} :
    p ∈ matchedEqualPairs L s ↔ p.1 < p.2 ∧ L p.1 = L p.2 ∧ s p.1 = s p.2 := by
  simp [matchedEqualPairs, and_assoc]

private def pairs (f g : Fin b → β) :=
  (Finset.univ : Finset (Fin b × Fin b)).filter fun p => f p.1 = g p.2

private def mult (f : Fin b → β) (x : β) := (Finset.univ.filter fun i => f i = x).card

private theorem pairs_card {U : Finset β} {f : Fin b → β} (hf : ∀ i, f i ∈ U)
    (g : Fin b → β) : (pairs f g).card = ∑ x ∈ U, mult f x * mult g x := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin b × Fin b => f p.1) (t := U)
    (s := pairs f g) (fun p _ => hf p.1)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : ((pairs f g).filter fun p => f p.1 = x) =
      (Finset.univ.filter fun i => f i = x) ×ˢ (Finset.univ.filter fun i => g i = x) := by
    ext p
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    exact ⟨fun h => ⟨h.2, h.1.symm.trans h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.1⟩⟩
  rw [he, Finset.card_product]
  rfl

private theorem mult_sum {U : Finset β} {f : Fin b → β} (hf : ∀ i, f i ∈ U) (w : β → ℕ) :
    ∑ x ∈ U, mult f x * w x = ∑ i, w (f i) := by
  simpa only [mult, Finset.sum_const, smul_eq_mul] using
    Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := U) (g := f) (fun i _ => hf i) w

private theorem gradient (a c k : ℕ) (hk : k = 0 ∨ k = 1) :
    2 * (a*c) + 2 * (a*k) + c ≤ a*a + c*c + 2 * (c*k) + a := by
  have h : a + 1 ≤ c ∨ c ≤ a := by omega
  have h' : c + 1 ≤ a ∨ a ≤ c := by omega
  rcases hk with rfl | rfl
  · rcases h with h | h
    · nlinarith [Nat.mul_le_mul (show a ≤ c by omega) h]
    · nlinarith [Nat.mul_le_mul h h, sq_nonneg ((a : ℤ) - c)]
  · rcases h' with h | h
    · nlinarith [Nat.mul_le_mul (show c ≤ a by omega) h]
    · nlinarith [Nat.mul_le_mul h h, sq_nonneg ((a : ℤ) - c)]

private theorem pairs_cut {f g : Fin b → β} (h : pairs g g = pairs f f)
    (w : β → ℕ) (hw : ∀ x, w x = 0 ∨ w x = 1) :
    (pairs f g).card + ∑ i, w (f i) ≤ (pairs f f).card + ∑ i, w (g i) := by
  let U := Finset.univ.image f ∪ Finset.univ.image g
  have hf (i) : f i ∈ U := Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  have hg (i) : g i ∈ U := Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ i))
  have hs := Finset.sum_le_sum (s := U) (fun x _ => gradient (mult f x) (mult g x) (w x) (hw x))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← pairs_card hf g, ← pairs_card hf f,
    ← pairs_card hg g, h, mult_sum hf w, mult_sum hg w] at hs
  have hsum {u : Fin b → β} (hu : ∀ i, u i ∈ U) : ∑ x ∈ U, mult u x = b := by
    simpa using mult_sum hu (fun _ => 1)
  rw [hsum hf, hsum hg] at hs
  omega

private theorem pairs_self_card (L : Fin b → α) (s : Fin b → ℂ) :
    (pairs (fun i => (L i, s i)) (fun i => (L i, s i))).card =
      b + 2 * (matchedEqualPairs L s).card := by
  let D := (Finset.univ : Finset (Fin b)).diag
  let E := matchedEqualPairs L s
  have he : pairs (fun i => (L i, s i)) (fun i => (L i, s i)) =
      D ∪ (E ∪ E.image Prod.swap) := by
    ext ⟨i, j⟩
    simp [pairs, D, E, Finset.mem_image, Prod.swap_eq_iff_eq_swap]
    grind
  have hd : Disjoint D (E ∪ E.image Prod.swap) := by
    simp [Finset.disjoint_left, D, E, Finset.mem_image, Prod.swap_eq_iff_eq_swap]
  have hd' : Disjoint E (E.image Prod.swap) := by
    simp [Finset.disjoint_left, E, Finset.mem_image, Prod.swap_eq_iff_eq_swap]
    grind
  rw [he, Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hd',
    Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
  simp [D, E]

/-- Every real interval of the form `(t-1,t]` contains at most the
number of slots plus twice the number of equality pairs minus the unit
pair count. No ordering of the real parts is required. -/
theorem matchedUnitPairs_add_slice_le (L : Fin b → α) (s : Fin b → ℂ) (t : ℝ) :
    (matchedUnitPairs L s).card +
      (Finset.univ.filter fun i => (s i).re ≤ t ∧ t < (s i).re + 1).card ≤
      b + 2 * (matchedEqualPairs L s).card := by
  let f := fun i => (L i, s i)
  let g := fun i => (L i, s i + 1)
  have h : pairs g g = pairs f f := by
    ext p
    simp [pairs, g, f]
  have hu : matchedUnitPairs L s ⊆ pairs f g := by
    intro p hp
    obtain ⟨_, hl, hs⟩ := mem_matchedUnitPairs.mp hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Prod.ext hl ((sub_eq_iff_eq_add.mp hs).trans (add_comm _ _))
  let w := fun x : α × ℂ => if x.2.re ≤ t then 1 else (0 : ℕ)
  have hc := pairs_cut h w (fun x => by unfold w; split <;> simp)
  have ha : ∑ i, w (f i) = (∑ i, w (g i)) +
      (Finset.univ.filter fun i => (s i).re ≤ t ∧ t < (s i).re + 1).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, f, g, Complex.add_re, Complex.one_re]
    split_ifs <;> first | rfl | grind
  rw [ha, show (pairs f f).card = _ from pairs_self_card L s] at hc
  have := Finset.card_le_card hu
  omega

theorem regular_of_matched_counts
    (hc : b - 1 + 2 * (matchedEqualPairs L s).card ≤ (matchedUnitPairs L s).card) :
    IsRegularDatumExponent L s := by
  intro i j he
  have hs : s i = s j := (Prod.mk.inj he).2
  have ht := matchedUnitPairs_add_slice_le L s (s i).re
  have hcard : (Finset.univ.filter fun k => (s k).re ≤ (s i).re ∧ (s i).re < (s k).re + 1).card ≤ 1 :=
    by omega
  exact Finset.card_le_one.mp hcard i (by simp) j (by simp [hs])

/-- All labelled unit gaps, allowing the larger exponent to occur later. -/
def allUnitPairs (L : Fin b → α) (s : Fin b → ℂ) : Finset (Fin b × Fin b) :=
  Finset.univ.filter fun p => L p.1 = L p.2 ∧ s p.1 - s p.2 = 1

theorem matchedEqualPairs_card_comp (L : Fin b → α) (s : Fin b → ℂ) (e : Equiv.Perm (Fin b)) :
    (matchedEqualPairs (L ∘ e) (s ∘ e)).card = (matchedEqualPairs L s).card := by
  let f := fun i => (L i, s i)
  have he : (pairs (f ∘ e) (f ∘ e)).card = (pairs f f).card := by
    refine Finset.card_equiv (Equiv.prodCongr e e) fun p => ?_
    simp [pairs]
  rw [show (pairs (f ∘ e) (f ∘ e)).card = _ from pairs_self_card (L ∘ e) (s ∘ e),
    show (pairs f f).card = _ from pairs_self_card L s] at he
  omega

theorem matchedUnitPairs_card_comp_of_antitone (L : Fin b → α) (s : Fin b → ℂ)
    (e : Equiv.Perm (Fin b)) (he : Antitone fun i => (s (e i)).re) :
    (matchedUnitPairs (L ∘ e) (s ∘ e)).card = (allUnitPairs L s).card := by
  refine Finset.card_equiv (Equiv.prodCongr e e) fun p => ?_
  simp only [mem_matchedUnitPairs, allUnitPairs, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.comp_apply, Equiv.prodCongr_apply]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra! hn
  have hr := congrArg Complex.re h.2
  rw [Complex.sub_re, Complex.one_re] at hr
  change (s (e p.1)).re - (s (e p.2)).re = 1 at hr
  linarith [show (s (e p.1)).re ≤ (s (e p.2)).re from he hn]

open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open DatumGramContour (sourceLabels)
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}

theorem HasDatumPacketEvaluation.speh_of_matched_counts
    (H : HasDatumPacketEvaluation d hd S φ s) (hb : 1 < b)
    (hc : b - 1 + 2 * (matchedEqualPairs (sourceLabels S) s).card ≤
      (matchedUnitPairs (sourceLabels S) s).card) :
    HasResidualSpehShape F d (datumNormTwists F S s) := by
  have hr := regular_of_matched_counts hc
  apply H.speh_of_interval hb (Equiv.refl _)
  apply eq_interval_of_unit_gaps H.sum_eq_zero
  exact fun i j hij => (hr.consecutive ((Nat.le_add_right _ _).trans hc) i j hij).2

/-- An order-independent criterion. Only the array of exponents and labels
is sorted, so no permutation property of the packet is needed. -/
theorem HasDatumPacketEvaluation.speh_of_all_counts
    (H : HasDatumPacketEvaluation d hd S φ s) (hb : 1 < b)
    (hc : b - 1 + 2 * (matchedEqualPairs (sourceLabels S) s).card ≤
      (allUnitPairs (sourceLabels S) s).card) :
    HasResidualSpehShape F d (datumNormTwists F S s) := by
  let e := Tuple.sort (fun i => -(s i).re)
  have he : Antitone fun i => (s (e i)).re :=
    fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(s i).re) h)
  rw [← matchedUnitPairs_card_comp_of_antitone _ _ e he,
    ← matchedEqualPairs_card_comp _ _ e] at hc
  have hr := regular_of_matched_counts hc
  have hsum : ∑ i, (s ∘ e) i = 0 := (Equiv.sum_comp e s).trans H.sum_eq_zero
  have hi := eq_interval_of_unit_gaps hsum fun i j hij =>
    (hr.consecutive ((Nat.le_add_right _ _).trans hc) i j hij).2
  apply H.speh_of_interval hb e.symm
  funext i
  simpa using congrFun hi (e.symm i)

end Langlands.Global.GeneralLinearResidual
