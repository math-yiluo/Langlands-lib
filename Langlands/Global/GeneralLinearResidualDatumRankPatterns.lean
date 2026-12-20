import Langlands.Global.GeneralLinearResidualDatumRemainingJumps

/-! # Finite rank and label tests for a direct interval expansion -/
noncomputable section
open NumberField Langlands.GeneralLinear
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {α : Type*} {L : Fin b → α} {d : Fin b → ℕ}

/-- Three ordered slots with a consecutive equal-label pair whose ranks
can be read in reverse order on three ordered slots. -/
def HasReversedTriple (d : Fin b → ℕ) (L : Fin b → α) : Prop :=
  ∃ i j k x y z, i < j ∧ j < k ∧ x < y ∧ y < z ∧
    d i = d z ∧ d j = d y ∧ d k = d x ∧ (L i = L j ∨ L j = L k)

private theorem exists_reverse_fibres (d : Fin b → ℕ) :
    ∃ w : Equiv.Perm (Fin b), (∀ i, d (w i) = d i) ∧
      ∀ i j, i < j → d i = d j → w j < w i := by
  let U (n : ℕ) := Finset.univ.filter fun i => d i = n
  let e (n : ℕ) := (U n).orderIsoOfFin rfl
  let r (n : ℕ) (i : ↥(U n)) : ↥(U n) := e n ((e n).symm i).rev
  have anti (n) : StrictAnti (r n) :=
    fun _ _ h => (e n).strictMono (Fin.rev_strictAnti ((e n).symm.strictMono h))
  let f (i : Fin b) := (r (d i) ⟨i, by simp [U]⟩).val
  have hf (i) : d (f i) = d i := (Finset.mem_filter.mp (r (d i) ⟨i, by simp [U]⟩).property).2
  have he (i n) (h : d i = n) : f i = (r n ⟨i, by simp [U, h]⟩).val := by subst n; rfl
  have ha (i j) (h : i < j) (hh : d i = d j) : f j < f i := by
    rw [he i _ hh, he j _ rfl]
    exact anti (d j) (show (⟨i, by simp [U, hh]⟩ : ↥(U (d j))) < ⟨j, by simp [U]⟩ from h)
  have hi : Function.Injective f := by
    intro i j hij
    have hh := (hf i).symm.trans ((congrArg d hij).trans (hf j))
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((ha i j h hh).ne hij.symm)
    · exact h
    · exact False.elim ((ha j i h hh.symm).ne hij)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), hf, ha⟩

private theorem extend_image (w : Equiv.Perm (Fin b)) (hw : ∀ i, d (w i) = d i)
    {i x : Fin b} (h : d i = d x) :
    ∃ v : Equiv.Perm (Fin b), (∀ i, d (v i) = d i) ∧ v i = x ∧
      ∀ a, a ≠ i → w a ≠ x → v a = w a := by
  refine ⟨Equiv.swap (w i) x * w, ?_, by simp, fun a hi hx => ?_⟩
  · intro a
    rw [Equiv.Perm.mul_apply, ← hw a]
    by_cases hi : w a = w i
    · rw [hi, Equiv.swap_apply_left, hw, h]
    by_cases hx : w a = x
    · rw [hx, Equiv.swap_apply_right, hw, h]
    rw [Equiv.swap_apply_of_ne_of_ne hi hx]
  · exact Equiv.swap_apply_of_ne_of_ne (w.injective.ne hi) hx

theorem HasReversedTriple.obstructed (H : HasReversedTriple d L) : HasObstructedPair d L := by
  obtain ⟨i, j, k, x, y, z, hij, hjk, hxy, hyz, hi, hj, hk, hl⟩ := H
  obtain ⟨u, hu, hui, _⟩ := extend_image 1 (fun _ => rfl) hi
  obtain ⟨v, hv, hvj, ha⟩ := extend_image u hu hj
  have hvi := (ha i hij.ne (by rw [hui]; exact hyz.ne')).trans hui
  obtain ⟨w, hw, hwk, hb⟩ := extend_image v hv hk
  have hwi := (hb i (hij.trans hjk).ne (by rw [hvi]; exact (hxy.trans hyz).ne')).trans hvi
  have hwj := (hb j hjk.ne (by rw [hvj]; exact hxy.ne')).trans hvj
  have hji : w j < w i := by rwa [hwj, hwi]
  have hkj : w k < w j := by rwa [hwk, hwj]
  refine ⟨w, hw, ?_⟩
  rcases hl with hl | hl
  · exact ⟨i, j, hij, hl, hji, fun h => (h.1 (j, k)
      ((mem_permutationInversions_iff b w _).mpr ⟨hjk, hkj⟩)).2 rfl⟩
  · exact ⟨j, k, hjk, hl, hkj, fun h => (h.1 (i, j)
      ((mem_permutationInversions_iff b w _).mpr ⟨hij, hji⟩)).1 rfl⟩

theorem card_labels_le_one_of_noObstruction (hr : ∀ i j, L i = L j → d i = d j)
    (h : ¬ HasObstructedPair d L) : (dominantPairs L).card ≤ 1 := by
  obtain ⟨w, hw, ha⟩ := exists_reverse_fibres d
  have hi (p) (hp : p ∈ dominantPairs L) : w p.2 < w p.1 :=
    ha _ _ (mem_dominantPairs.mp hp).1 (hr _ _ (mem_dominantPairs.mp hp).2)
  have hm (p) (hp : p ∈ dominantPairs L) : p ∈ dominantInversions L w :=
    Finset.mem_inter.mpr ⟨hp, (mem_permutationInversions_iff b w _).mpr
      ⟨(mem_dominantPairs.mp hp).1, hi p hp⟩⟩
  have hs (p) (hp : p ∈ dominantPairs L) : AllowsPairShift L w p.1 p.2 :=
    Classical.byContradiction fun hn => h ⟨w, hw, _, _, (mem_dominantPairs.mp hp).1,
      (mem_dominantPairs.mp hp).2, hi p hp, hn⟩
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  obtain ⟨h₁, h₂⟩ := (hs p hp).2 q (hm q hq)
  obtain ⟨h₃, h₄⟩ := (hs q hq).2 p (hm p hp)
  have he := le_antisymm h₁ h₃
  exact Prod.ext he (le_antisymm (h₄ he) (h₂ he.symm))

theorem noObstruction_iff (hr : ∀ i j, L i = L j → d i = d j) :
    ¬ HasObstructedPair d L ↔ (dominantPairs L).card ≤ 1 ∧ ¬ HasReversedTriple d L := by
  refine ⟨fun h => ⟨card_labels_le_one_of_noObstruction hr h, fun ht => h ht.obstructed⟩, ?_⟩
  rintro ⟨hc, ht⟩ ⟨w, hw, j, k, hjk, he, hk, hn⟩
  apply hn
  constructor
  · rintro ⟨a,c⟩ hp
    obtain ⟨hac, hca⟩ : a < c ∧ w c < w a := (mem_permutationInversions_iff b w _).mp hp
    change c ≠ j ∧ a ≠ k
    constructor
    · rintro rfl
      exact ht ⟨a, c, k, w k, w c, w a, hac, hjk, hk, hca,
        (hw _).symm, (hw _).symm, (hw _).symm, Or.inr he⟩
    · rintro rfl
      exact ht ⟨j, a, c, w c, w a, w j, hjk, hac, hca, hk,
        (hw _).symm, (hw _).symm, (hw _).symm, Or.inl he⟩
  · intro p hp
    have heq : p = (j, k) := Finset.card_le_one.mp hc _ (dominantInversions_subset _ _ hp) _
      (mem_dominantPairs.mpr ⟨hjk, he⟩)
    subst p
    exact ⟨le_rfl, fun _ => le_rfl⟩

theorem noObstruction_of_card_ranks_le_one (hr : ∀ i j, L i = L j → d i = d j)
    (hc : (dominantPairs d).card ≤ 1) : ¬ HasObstructedPair d L := by
  apply (noObstruction_iff hr).mpr
  constructor
  · refine (Finset.card_le_card ?_).trans hc
    intro p hp
    obtain ⟨hlt, he⟩ := mem_dominantPairs.mp hp
    exact mem_dominantPairs.mpr ⟨hlt, hr _ _ he⟩
  · rintro ⟨i, j, k, x, y, z, hij, hjk, hxy, hyz, hi, hj, hk, h⟩
    have uniq {a c u v : Fin b} (hac : a < c) (huv : u < v)
        (he : d a = d c) (hf : d u = d v) : (a, c) = (u, v) :=
      Finset.card_le_one.mp hc _ (mem_dominantPairs.mpr ⟨hac, he⟩) _
        (mem_dominantPairs.mpr ⟨huv, hf⟩)
    rcases h with h | h
    · have he := hr _ _ h
      have hy : i = y := congrArg Prod.fst (uniq hij hyz he (hj.symm.trans (he.symm.trans hi)))
      have hx := hxy.trans (hy ▸ hij : y < j)
      exact hjk.ne (congrArg Prod.snd (uniq hij (hx.trans hjk) he hk.symm))
    · have he := hr _ _ h
      have hy : k = y := congrArg Prod.snd (uniq hjk hxy he (hk.symm.trans (he.symm.trans hj)))
      have hz := hjk.trans (hy.symm ▸ hyz : k < z)
      exact hij.ne (congrArg Prod.fst (uniq (hij.trans hz) hjk hi he))

open CuspidalPairPoles (IsTrivialOnSplitCentre)

/-- The possible repeated rank may occupy an arbitrary pair of slots. -/
theorem DatumGramContour.expansion_of_card_ranks_le_one
    {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {hd : ∑ i, (d i + 1) = a + 1} {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ} {f : (Fin b → ℝ) → ℂ}
    (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (hb : 1 < b)
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ)
    (h : (dominantPairs d).card ≤ 1) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    ∃ u : DatumCentreSpace d, C.Regular (C.centreEquiv.symm u) ∧ C.IntegrableInitialKernel φ f u ∧
      C.averagedPairing hc φ f u ∈ intervalGramSpan b (HasCommonDatumClass F S) :=
  C.expansion_of_noObstruction hc hb hS hφ
    (noObstruction_of_card_ranks_le_one (fun _ _ he => congrArg PositiveRankCuspidalClass.rankIndex he) h)
    hf hs

end Langlands.Global.GeneralLinearResidual
