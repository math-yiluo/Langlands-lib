import Langlands.Representation.RealReductive.HermitianInertiaLimit

/-! # Leading terms of Gram entries from root commutators -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Filter
open scoped _root_.Topology

variable {X I : Type*} [TopologicalSpace X] (l : Filter X)

/-- The limit has sign `s` in the matching case and vanishes otherwise. -/
def SignedLimit (s : ℝ) (P : Prop) (f : X → ℂ) : Prop :=
  Continuous f ∧ ∃ r : ℝ, Tendsto f l (𝓝 (r : ℂ)) ∧ (P → 0 < s * r) ∧ (¬P → r = 0)

namespace SignedLimit

variable {l} {s b : ℝ} {P Q : Prop} {f g : X → ℂ}

theorem zero (h : ¬P) : SignedLimit l s P (fun _ => 0) :=
  ⟨continuous_const, 0, by simpa using (tendsto_const_nhds (x := (0 : ℂ)) (f := l)),
    fun hp => (h hp).elim, fun _ => rfl⟩

theorem congr (hf : SignedLimit l s P f) (h : P ↔ Q) : SignedLimit l s Q f := propext h ▸ hf

theorem mul (hf : SignedLimit l s P f) (hg : SignedLimit l b True g) :
    SignedLimit l (b * s) P (fun t => g t * f t) := by
  obtain ⟨hc, r, hr, hp, hn⟩ := hf
  obtain ⟨hd, u, hu, hq, _⟩ := hg
  refine ⟨hd.mul hc, u * r, by rw [Complex.ofReal_mul]; exact hu.mul hr, ?_, ?_⟩
  · intro h
    rw [mul_mul_mul_comm]
    exact mul_pos (hq trivial) (hp h)
  · intro h
    rw [hn h, mul_zero]

theorem add (hf : SignedLimit l s P f) (hg : SignedLimit l s Q g) (hq : Q → P) :
    SignedLimit l s P (fun t => g t + f t) := by
  obtain ⟨hc, r, hr, hp, hn⟩ := hf
  obtain ⟨hd, u, hu, hq', hn'⟩ := hg
  refine ⟨hd.add hc, u + r, by rw [Complex.ofReal_add]; exact hu.add hr, ?_, ?_⟩
  · intro h
    rw [mul_add]
    apply add_pos_of_nonneg_of_pos _ (hp h)
    by_cases h' : Q
    · exact (hq' h').le
    · simp [hn' h']
  · intro h
    rw [hn h, hn' (mt hq h), zero_add]

theorem add_small (hf : SignedLimit l s P f) (hg : SignedLimit l b Q g)
    {c : X → ℂ} (hc : Continuous c) (hl : Tendsto c l (𝓝 0)) :
    SignedLimit l s P (fun t => f t + c t * g t) := by
  obtain ⟨h, r, hr, hp, hn⟩ := hf
  obtain ⟨h', u, hu, _, _⟩ := hg
  exact ⟨h.add (hc.mul h'), r, by simpa using hr.add (hl.mul hu), hp, hn⟩

end SignedLimit

/-- `A v u` pairs two raising words, while `C p i v u` inserts the adjoint
lowering operator `i` between the prefix `p` and the suffix `v` on the left. -/
structure GramRecursion (ε : I → ℤ) (A : List I → List I → X → ℂ)
    (C : List I → I → List I → List I → X → ℂ) : Prop where
  unit : A [] [] = fun _ => 1
  vacuum : ∀ i v, A (i :: v) [] = fun _ => 0
  adjoint : ∀ i v u, A v (i :: u) = C [] i v u
  kill : ∀ p i u, C p i [] u = fun _ => 0
  same : ∀ p i v u, ∃ c : X → ℂ, SignedLimit l (ε i) True c ∧
    C p i (i :: v) u = fun t => C (p ++ [i]) i v u t + c t * A (p ++ v) u t
  other : ∀ p i j v u, i ≠ j → ∃ (c : X → ℂ) (k : I), Continuous c ∧ Tendsto c l (𝓝 0) ∧
    ((C p i (j :: v) u = fun t => C (p ++ [j]) i v u t + c t * A (p ++ k :: v) u t) ∨
     (C p i (j :: v) u = fun t => C (p ++ [j]) i v u t + c t * C p k v u t))

namespace GramRecursion

variable {l} {ε : I → ℤ} {A : List I → List I → X → ℂ}
    {C : List I → I → List I → List I → X → ℂ} (h : GramRecursion l ε A C)

private def sign (ε : I → ℤ) (u : List I) : ℝ := ((u.map ε).prod : ℤ)

private def matchAt (p : List I) (i : I) (v u : List I) : Prop :=
  (↑(p ++ v) : Multiset I) = ↑(i :: u) ∧ i ∈ v

include h in
private theorem commute (n : ℕ)
    (ih : ∀ v u : List I, v.length + u.length < n →
      SignedLimit l (sign ε u) ((v : Multiset I) = ↑u) (A v u))
    (u v p : List I) (i : I) (hn : p.length + v.length + u.length < n) :
    SignedLimit l (sign ε (i :: u)) (matchAt p i v u) (C p i v u) := by
  induction v generalizing p i with
  | nil => rw [h.kill]; exact SignedLimit.zero (by simp [matchAt])
  | cons j v hv =>
    have ht := hv (p ++ [j]) i (by simp at hn ⊢; omega)
    by_cases hij : i = j
    · subst j
      obtain ⟨c, hc, he⟩ := h.same p i v u
      rw [he]
      have ha := (ih (p ++ v) u (by simp only [List.length_append, List.length_cons] at *; omega)).mul hc
      have hs : sign ε (i :: u) = ε i * sign ε u := by simp [sign]
      rw [← hs] at ha
      have hm : (↑(p ++ v) : Multiset I) = ↑u ↔ matchAt p i (i :: v) u := by
        simp only [matchAt, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons,
          Multiset.cons_inj_right, List.mem_cons_self, and_true]
      exact (ha.congr hm).add ht fun hh => by
        refine ⟨?_, by simp⟩
        simpa [List.append_assoc] using hh.1
    · obtain ⟨c, k, hc, hl, he⟩ := h.other p i j v u hij
      have hm : matchAt (p ++ [j]) i v u ↔ matchAt p i (j :: v) u := by
        simp [matchAt, List.append_assoc, hij]
      rcases he with he | he <;> rw [he]
      · exact (ht.congr hm).add_small (ih (p ++ k :: v) u
          (by simp only [List.length_append, List.length_cons] at *; omega)) hc hl
      · exact (ht.congr hm).add_small (hv p k (by simp only [List.length_cons] at *; omega)) hc hl

include h in
theorem entry (v u : List I) :
    SignedLimit l (((u.map ε).prod : ℤ) : ℝ) ((v : Multiset I) = ↑u) (A v u) := by
  suffices ∀ n : ℕ, ∀ v u : List I, v.length + u.length < n →
      SignedLimit l (sign ε u) ((v : Multiset I) = ↑u) (A v u) from this _ v u (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro v u hn
    cases u with
    | nil =>
      cases v with
      | nil =>
        rw [h.unit]
        exact ⟨continuous_const, 1, by rw [Complex.ofReal_one]; exact tendsto_const_nhds, by simp [sign], by simp⟩
      | cons i v => rw [h.vacuum]; exact SignedLimit.zero (by simp)
    | cons i u =>
      rw [h.adjoint]
      apply (h.commute n ih u v [] i (by simp at hn ⊢; omega)).congr
      simp only [matchAt, List.nil_append, and_iff_left_iff_imp]
      intro he
      have hi : i ∈ (v : Multiset I) := by rw [he]; simp
      exact hi

end GramRecursion
end Langlands.RealReductive.Zuckerman
