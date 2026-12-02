import Langlands.Automorphic.Unramified.ComplexPlaceParameterNorm
import Langlands.Representation.Archimedean.ComplexTemperedSortedReduction
import Langlands.Representation.Archimedean.ComplexUnlinkedParameterRecoveryStatement

/-! # Recovery of an unlinked complex parameter from its two exponent lists -/

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.LocalFactor.Archimedean

/-- Two complex numbers lie in the same coset of the integers. -/
private def SameIntegerCoset (a b : ℂ) : Prop :=
  ∃ k : ℤ, a - b = (k : ℂ)

private theorem sameIntegerCoset_refl (a : ℂ) : SameIntegerCoset a a :=
  ⟨0, by simp⟩

private theorem exponent_coset (d : ComplexCharacterData) (c : ℂ) :
    SameIntegerCoset d.zExponent c ↔ SameIntegerCoset d.zBarExponent c := by
  have h : d.zExponent - d.zBarExponent = (d.weight : ℂ) := by
    unfold ComplexCharacterData.zExponent ComplexCharacterData.zBarExponent
    ring
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - d.weight, ?_⟩
    push_cast
    linear_combination hk - h
  · rintro ⟨k, hk⟩
    refine ⟨k + d.weight, ?_⟩
    push_cast
    linear_combination hk + h

private theorem exists_negative_integer_difference {a b c : ℂ}
    (ha : SameIntegerCoset a c) (hb : SameIntegerCoset b c)
    (hle : a.re ≤ b.re) (hne : a ≠ b) :
    ∃ k : ℤ, k < 0 ∧ a - b = (k : ℂ) := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  have hk : a - b = ((p - q : ℤ) : ℂ) := by
    push_cast
    linear_combination hp - hq
  have hreal : ((p - q : ℤ) : ℝ) = a.re - b.re := by
    simpa only [Complex.intCast_re, Complex.sub_re] using (congrArg Complex.re hk).symm
  have hnonzero : p - q ≠ 0 := by
    intro heq
    apply hne
    simpa [heq, sub_eq_zero] using hk
  have hnonpos : p - q ≤ 0 := by
    exact_mod_cast hreal.le.trans (sub_nonpos.mpr hle)
  exact ⟨p - q, lt_of_le_of_ne hnonpos hnonzero, hk⟩

private theorem eq_of_exponents {d e : ComplexCharacterData}
    (hx : d.zExponent = e.zExponent) (hy : d.zBarExponent = e.zBarExponent) : d = e := by
  unfold ComplexCharacterData.zExponent at hx
  unfold ComplexCharacterData.zBarExponent at hy
  have hw : (d.weight : ℂ) = (e.weight : ℂ) := by
    linear_combination hx - hy
  have hweight : d.weight = e.weight := by exact_mod_cast hw
  have hexp : d.exponent = e.exponent := by
    linear_combination (hx + hy) / 2
  refine Automorphic.Unramified.ComplexCharacterDataLemmas.ext ?_ hweight hexp
  ext z
  rw [d.character_eq, e.character_eq, hweight, hexp]

private theorem exists_pair_of_extremal_exponents {ds : List ComplexCharacterData}
    (hu : IsComplexUnlinked ds) {x y c : ℂ}
    (hx : x ∈ ds.map ComplexCharacterData.zExponent)
    (hy : y ∈ ds.map ComplexCharacterData.zBarExponent)
    (hxc : SameIntegerCoset x c) (hyc : SameIntegerCoset y c)
    (hmin : ∀ a ∈ ds.map ComplexCharacterData.zExponent, SameIntegerCoset a c → x.re ≤ a.re)
    (hmax : ∀ a ∈ ds.map ComplexCharacterData.zBarExponent, SameIntegerCoset a c → a.re ≤ y.re) :
    ∃ d ∈ ds, d.zExponent = x ∧ d.zBarExponent = y := by
  obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hx
  obtain ⟨e, he, hey⟩ := List.mem_map.mp hy
  by_cases hdy : d.zBarExponent = y
  · exact ⟨d, hd, hdx, hdy⟩
  by_cases hex : e.zExponent = x
  · exact ⟨e, he, hex, hey⟩
  have hdxc : SameIntegerCoset d.zExponent c := hdx ▸ hxc
  have heyc : SameIntegerCoset e.zBarExponent c := hey ▸ hyc
  have hdyc := (exponent_coset d c).mp hdxc
  have hexc := (exponent_coset e c).mpr heyc
  obtain ⟨p, hp, hdiffp⟩ := exists_negative_integer_difference hdxc hexc
    (hdx ▸ hmin e.zExponent (List.mem_map_of_mem he) hexc) (hdx ▸ Ne.symm hex)
  obtain ⟨q, hq, hdiffq⟩ := exists_negative_integer_difference hdyc heyc
    (hey ▸ hmax d.zBarExponent (List.mem_map_of_mem hd) hdyc) (hey ▸ hdy)
  have : Std.Symm (fun a b : ComplexCharacterData => ¬ IsComplexLinked a b) :=
    ⟨fun _ _ h => ComplexTemperedSorted.not_linked_symm h⟩
  change ds.Pairwise (fun a b => ¬ IsComplexLinked a b) at hu
  have hne : d ≠ e := fun h => hex (h ▸ hdx)
  exact (hu.forall hd he hne ⟨p, q, mul_pos_of_neg_of_neg hp hq, hdiffp, hdiffq⟩).elim

/-- Remove a common character pairing the least `z` exponent and the greatest conjugate
exponent in one coset, then induct on the remaining list. -/
theorem complexUnlinkedParameterRecovery : ComplexUnlinkedParameterRecoveryStatement := by
  classical
  intro ds ds' hu hu' hx hy
  generalize hlen : ds.length = n
  induction n using Nat.strong_induction_on generalizing ds ds' with
  | h n ih =>
    rcases ds with _ | ⟨d₀, tail⟩
    · have hnil := hx.length_eq
      simp only [List.map_nil, List.length_nil, List.length_map] at hnil
      have h := List.length_eq_zero_iff.mp hnil.symm
      simpa only [h] using List.Perm.refl ([] : List ComplexCharacterData)
    let ds := d₀ :: tail
    let c := d₀.zExponent
    let C := ds.toFinset.filter (fun d => SameIntegerCoset d.zExponent c)
    have hC : C.Nonempty := ⟨d₀, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr List.mem_cons_self, sameIntegerCoset_refl c⟩⟩
    obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image C
      (fun d : ComplexCharacterData => d.zExponent.re) hC
    obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image C
      (fun d : ComplexCharacterData => d.zBarExponent.re) hC
    have hamem : a.zExponent ∈ ds.map ComplexCharacterData.zExponent :=
      List.mem_map_of_mem (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
    have hbmem : b.zBarExponent ∈ ds.map ComplexCharacterData.zBarExponent :=
      List.mem_map_of_mem (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
    have hac := (Finset.mem_filter.mp ha).2
    have hbc := (exponent_coset b c).mp (Finset.mem_filter.mp hb).2
    have hmin (z : ℂ) (hz : z ∈ ds.map ComplexCharacterData.zExponent)
        (hzc : SameIntegerCoset z c) : a.zExponent.re ≤ z.re := by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
      exact hamin e (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hzc⟩)
    have hmax (z : ℂ) (hz : z ∈ ds.map ComplexCharacterData.zBarExponent)
        (hzc : SameIntegerCoset z c) : z.re ≤ b.zBarExponent.re := by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
      exact hbmax e (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,
        (exponent_coset e c).mpr hzc⟩)
    obtain ⟨d, hd, hz, hzBar⟩ := exists_pair_of_extremal_exponents hu hamem hbmem
      hac hbc hmin hmax
    obtain ⟨e, he, hz', hzBar'⟩ := exists_pair_of_extremal_exponents hu'
      (hx.mem_iff.mp hamem) (hy.mem_iff.mp hbmem) hac hbc
      (fun z hz => hmin z (hx.mem_iff.mpr hz)) (fun z hz => hmax z (hy.mem_iff.mpr hz))
    have heq := eq_of_exponents (hz.trans hz'.symm) (hzBar.trans hzBar'.symm)
    subst e
    have hp := List.perm_cons_erase hd
    have hp' := List.perm_cons_erase he
    have hlt : (ds.erase d).length < n := by
      have hpos := List.length_pos_of_mem hd
      have hlen' : ds.length = n := hlen
      rw [List.length_erase_of_mem hd]
      omega
    have hrest := ih (ds.erase d).length hlt (ds.erase d) (ds'.erase d)
      (List.Pairwise.sublist List.erase_sublist hu) (List.Pairwise.sublist List.erase_sublist hu')
      (List.Perm.cons_inv ((hp.map _).symm.trans (hx.trans (hp'.map _))))
      (List.Perm.cons_inv ((hp.map _).symm.trans (hy.trans (hp'.map _)))) rfl
    exact hp.trans ((hrest.cons d).trans hp'.symm)

end Langlands.Archimedean
