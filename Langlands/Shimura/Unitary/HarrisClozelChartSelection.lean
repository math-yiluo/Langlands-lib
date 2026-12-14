import Langlands.Shimura.Unitary.HarrisClozelMomentComparison

noncomputable section

set_option autoImplicit false

open Filter

namespace Langlands.Shimura.HarrisClozel

variable {W : Type*}

private theorem distinct_choices (s : ℕ → Set W) (hs : ∀ n, (s n).Infinite) :
    ∃ f : ℕ → W, Function.Injective f ∧ ∀ n, f n ∈ s n := by
  classical
  let step (n : ℕ) (g : ∀ m, m < n → W) :=
    (hs n).exists_notMem_finite (Set.finite_range (fun i : Fin n => g i i.2))
  let f : ℕ → W := fun n => Nat.strongRecOn (motive := fun _ => W) n
    (fun n g => (step n g).choose)
  have he (n : ℕ) : f n = (step n (fun m _ => f m)).choose := by
    unfold f
    rw [Nat.strongRecOn_eq]
  have hf (n : ℕ) : f n ∈ s n ∧ f n ∉ Set.range (fun i : Fin n => f i) := by
    have h := (step n (fun m _ => f m)).choose_spec
    rw [← he] at h
    exact h
  have hne (m n : ℕ) (h : m < n) : f m ≠ f n := fun e => (hf n).2 ⟨⟨m, h⟩, e⟩
  refine ⟨f, fun m n e => ?_, fun n => (hf n).1⟩
  exact le_antisymm (le_of_not_gt fun h => hne n m h e.symm) (le_of_not_gt fun h => hne m n h e)

variable {κ : Type*} {C : W → Type*} (b : κ → ℂ) (R : κ → ∀ w, C w → Prop)

/-- The nonzero summands where the desired local conclusion fails for some
choice at infinitely many places. -/
def exceptionalSummands : Set κ :=
  {j | b j ≠ 0 ∧ ¬ ∀ᶠ w in cofinite, ∀ c, R j w c}

/-- Select one family of local choices that detects every nonzero summand with
infinitely many failures. Only the support of the coefficients needs to be countable. -/
theorem exists_detecting_family (hb : Summable b) (c₀ : ∀ w, C w) :
    ∃ c : ∀ w, C w, ∀ j, b j ≠ 0 → (∀ w, R j w (c w)) → ∀ᶠ w in cofinite, ∀ u, R j w u := by
  classical
  let S := exceptionalSummands b R
  have hS : S.Countable := hb.countable_support.mono (fun _ h => h.1)
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨c₀, fun j hj _ => by_contra fun hn => Set.notMem_empty j (h ▸ (show j ∈ S from ⟨hj, hn⟩))⟩
  have : Nonempty S := h.to_subtype
  have : Countable S := hS.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat S
  let s (n : ℕ) := {w | ¬ ∀ u, R (e n).1 w u}
  have hs (n : ℕ) : (s n).Infinite := fun hfin => (e n).2.2 (eventually_cofinite.mpr hfin)
  obtain ⟨f, hf, hbad⟩ := distinct_choices s hs
  have hx (w : W) : ∃ u : C w, ∀ n, f n = w → ¬ R (e n).1 w u := by
    by_cases hw : w ∈ Set.range f
    · obtain ⟨n, rfl⟩ := hw
      obtain ⟨u, hu⟩ := not_forall.mp (hbad n)
      exact ⟨u, fun m hm => by rwa [hf hm]⟩
    · exact ⟨c₀ w, fun n hn => (hw ⟨n, hn⟩).elim⟩
  choose c hc using hx
  refine ⟨c, fun j hj hR => ?_⟩
  by_contra hbad'
  obtain ⟨n, hn⟩ := he ⟨j, hj, hbad'⟩
  have ht := hc (f n) n rfl
  rw [hn] at ht
  exact ht (hR _)

variable {ι : Type*} {H : W → Type*} [∀ w, Monoid (H w)]
  (χ : (∀ w, C w) → ι → (w : W) → H w →* ℂ)
  (ψ : (∀ w, C w) → κ → (w : W) → H w →* ℂ) (a : ι → ℂ)

/-- A simultaneous cofinite conclusion for all local choices from comparisons
for one family of choices at a time. -/
theorem exists_matching_summand_cofinite (c₀ : ∀ w, C w)
    (hb : ∀ c (x : W) (h : H x), ∃ L : ℝ, (∀ i, ‖χ c i x h‖ ≤ L) ∧ ∀ j, ‖ψ c j x h‖ ≤ L)
    (hs : ∀ c (x : W) (h : H x), ∃ k : H x,
      (∀ i, χ c i x k = starRingEnd ℂ (χ c i x h)) ∧ ∀ j, ψ c j x k = starRingEnd ℂ (ψ c j x h))
    (he : ∀ c T, ∃ d, d ≠ 0 ∧ MomentComparison (χ c) (ψ c) a b T d)
    (i₀ : ι) (ha : a i₀ ≠ 0) (hi : ∀ c i, (∀ x, χ c i x = χ c i₀ x) → a i ≠ 0 → i = i₀)
    (hR : ∀ c j, b j ≠ 0 → (∀ x, ψ c j x = χ c i₀ x) → ∀ w, R j w (c w)) :
    ∃ j, b j ≠ 0 ∧ ∀ᶠ w in cofinite, ∀ u, R j w u := by
  obtain ⟨_, _, h₀⟩ := he c₀ ∅
  obtain ⟨_, _, hsum⟩ := h₀ 1
  have h : Summable b := by simpa using hsum.summable
  obtain ⟨c, hc⟩ := exists_detecting_family b R h c₀
  obtain ⟨j, hj, hmatch⟩ := exists_matching_summand (χ c) (ψ c) a b (hb c) (hs c) (he c) i₀ ha (hi c)
  exact ⟨j, hj, hc j hj (hR c j hj hmatch)⟩

end Langlands.Shimura.HarrisClozel
