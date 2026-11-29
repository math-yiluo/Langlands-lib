import Langlands.Group.RelativeWeylRankOneChain

/-!
# Reduced chains of rank-one steps in a finite Coxeter group

The chain of rank-one steps `x = g_{m-1} ⋯ g_0` of `hasRankOneChain_of_right_minimal` is built
by the recursion of Bernstein–Zelevinsky 6.5(2), (4): at each stage a right descent `a` of the
remaining element is removed together with the step `w₀^{L ∪ {a}} w₀^{L}`. Along this recursion
the lengths add. This file records two consequences for every partial product `x_t`:

* `ℓ(x) = ℓ(x x_t⁻¹) + ℓ(x_t)`;
* the index `a_t` of the step is a right descent of `x x_t⁻¹ = g_{m-1} ⋯ g_t`.

From these, for every `u` with `ℓ(x u) = ℓ(x) + ℓ(u)` (in particular every `u ∈ W_I` when `x`
is right `I`-minimal), `ℓ(x_t u) < ℓ(s_{a_t} x_t u)`. In terms of roots: the root
`(x_t u)⁻¹ a_t` is positive and is made negative by `x u`.
-/

namespace Langlands.Group.RelativeWeylIndexing

universe u v

variable {B : Type u} {W : Type v} [Group W]
variable {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [DecidableEq B]

noncomputable section

/-- `x` is the product `g_{m-1} ⋯ g_0` of rank-one steps along a chain of index sets from `I`
to `J` (as in `HasRankOneChain`), such that for every `t` the lengths add in
`x = (x x_t⁻¹) x_t`, and the index `a_t` of the step `t` is a right descent of `x x_t⁻¹`. -/
def HasReducedRankOneChain (I J : Finset B) (x : W) : Prop :=
  ∃ (m : ℕ) (Ls : Fin (m + 1) → Finset B) (as : Fin m → B) (gs : Fin m → W)
    (xs : Fin (m + 1) → W),
    Ls 0 = I ∧ Ls (Fin.last m) = J ∧ xs 0 = 1 ∧ xs (Fin.last m) = x ∧
      ∀ t : Fin m, IsRankOneStep cs (Ls t.castSucc) (Ls t.succ) (as t) (gs t) ∧
        xs t.succ = gs t * xs t.castSucc ∧
        cs.length x = cs.length (x * (xs t.castSucc)⁻¹) + cs.length (xs t.castSucc) ∧
        cs.length (x * (xs t.castSucc)⁻¹ * cs.simple (as t)) <
          cs.length (x * (xs t.castSucc)⁻¹)

/-- The empty reduced chain. -/
theorem hasReducedRankOneChain_refl (I : Finset B) : HasReducedRankOneChain cs I I 1 :=
  ⟨0, fun _ => I, Fin.elim0, Fin.elim0, fun _ => 1, rfl, rfl, rfl, rfl, fun t => t.elim0⟩

/-- Prepending a rank-one step `g` along `a` to a reduced chain for `x`, when the lengths add
in `x g` and `a` is a right descent of `x g`. -/
theorem hasReducedRankOneChain_cons {I J K : Finset B} {a : B} {g x : W}
    (hg : IsRankOneStep cs I J a g) (hx : HasReducedRankOneChain cs J K x)
    (hlen : cs.length (x * g) = cs.length x + cs.length g)
    (hdesc : cs.length (x * g * cs.simple a) < cs.length (x * g)) :
    HasReducedRankOneChain cs I K (x * g) := by
  obtain ⟨m, Ls, as, gs, xs, h0, hlast, hx0, hxlast, hstep⟩ := hx
  refine ⟨m + 1, Fin.cons I Ls, Fin.cons a as, Fin.cons g gs,
    Fin.cons 1 (fun t => xs t * g), rfl, ?_, rfl, ?_, ?_⟩
  · rw [← Fin.succ_last, Fin.cons_succ, hlast]
  · rw [← Fin.succ_last, Fin.cons_succ, hxlast]
  · intro t
    refine Fin.cases ?_ (fun s => ?_) t
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [h0] using hg
      · simp [hx0]
      · simp
      · simpa using hdesc
    · rw [← Fin.succ_castSucc]
      simp only [Fin.cons_succ]
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hstep s
      have he : x * g * (xs s.castSucc * g)⁻¹ = x * (xs s.castSucc)⁻¹ := by group
      refine ⟨hs1, ?_, ?_, ?_⟩
      · rw [hs2, mul_assoc]
      · rw [he]
        have h1 := cs.length_mul_le (xs s.castSucc) g
        have h2 := cs.length_mul_le (x * (xs s.castSucc)⁻¹) (xs s.castSucc * g)
        rw [show x * (xs s.castSucc)⁻¹ * (xs s.castSucc * g) = x * g by group] at h2
        omega
      · rw [he]
        exact hs4

variable [Fintype B] [Finite W]

/-- **Reduced rank-one chains** (Bernstein–Zelevinsky 6.5(2), (4)). A right `IL`-minimal
element `x` conjugating `W_IL` onto `W_IM` has a reduced chain of rank-one steps from `IL` to
`IM`. The proof is the strong induction on the length of `x` of
`hasRankOneChain_of_right_minimal`, recording at each stage that the lengths add and that the
removed index is a right descent. -/
theorem hasReducedRankOneChain_of_right_minimal (n : ℕ) :
    ∀ (x : W) (IL IM : Finset B), cs.length x = n →
      (∀ y ∈ standardSubgroup cs IL, cs.length x ≤ cs.length (x * y)) →
      (∀ g, g ∈ standardSubgroup cs IM ↔ x⁻¹ * g * x ∈ standardSubgroup cs IL) →
      HasReducedRankOneChain cs IL IM x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x IL IM hn hxmin hc
  by_cases hx1 : x = 1
  · subst hx1
    have hLM : IL = IM := by
      apply standardSubgroup_injective cs
      ext g
      simpa using (hc g).symm
    subst hLM
    exact hasReducedRankOneChain_refl cs IL
  obtain ⟨α, hα⟩ := cs.exists_rightDescent_of_ne_one hx1
  have hα' : cs.length (x * cs.simple α) < cs.length x := hα
  have hαL : α ∉ IL := fun h => by
    have := length_lt_mul_simple_of_right_minimal cs hxmin h
    omega
  set S := insert α IL with hS_def
  have hLS : IL ⊆ S := Finset.subset_insert _ _
  have hαS : α ∈ S := Finset.mem_insert_self _ _
  obtain ⟨w₀, hw₀, hmax⟩ := exists_longest_mem cs S
  obtain ⟨wI, hwI, hmaxI⟩ := exists_longest_mem cs IL
  have hwIS := standardSubgroup_mono cs hLS hwI
  obtain ⟨K, hKS, -, hinto, honto⟩ := exists_simple_image cs
    (fun i hi => longest_mul_conj_simple cs hLS hw₀ hmax hwI hmaxI hi)
  have hpos : ∀ i ∈ IL, cs.length (w₀ * wI) < cs.length (w₀ * wI * cs.simple i) :=
    fun i hi => length_lt_longest_mul_mul_simple cs hLS hw₀ hmax hwI hmaxI hi
  have hchat := mem_standardSubgroup_iff_of_simple_bijection cs hinto honto
  -- `y = x wI` has every simple reflection of `S` as a right descent.
  have hlen_y := length_mul_of_right_minimal cs hxmin hwI
  have hdesc : ∀ j ∈ S, cs.length (x * wI * cs.simple j) < cs.length (x * wI) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjI
    · have hhM : x * wI * x⁻¹ ∈ standardSubgroup cs IM :=
        (hc _).mpr (by simpa [mul_assoc] using hwI)
      have hLmin : ∀ z ∈ standardSubgroup cs IM, cs.length x ≤ cs.length (z * x) := by
        intro z hz
        simpa using conj_left_minimal cs hc hxmin z hz 1 (standardSubgroup cs IL).one_mem
      have hadd := length_mul_of_left_minimal cs hLmin hhM
      rw [inv_mul_cancel_right] at hadd
      have hsub := cs.length_mul_le (x * wI * x⁻¹) (x * cs.simple j)
      rw [show x * wI * x⁻¹ * (x * cs.simple j) = x * wI * cs.simple j by group] at hsub
      omega
    · have h2 := length_mul_of_right_minimal cs hxmin
        ((standardSubgroup cs IL).mul_mem hwI (simple_mem_standardSubgroup cs hjI))
      have h3 := length_longest_mul_simple cs hwI hmaxI hjI
      rw [mul_assoc]
      omega
  -- Hence `x wI = x' w₀` with `x'` minimal in `x' W_S`.
  obtain ⟨x', u, hu, hy, hx'min⟩ := exists_right_minimal_decomposition cs S (x * wI)
  have hu0 : u = w₀ := by
    apply eq_longest_of_forall_descent cs hw₀ hmax hu
    intro j hj
    have h1 := length_mul_of_right_minimal cs hx'min hu
    have h2 := length_mul_of_right_minimal cs hx'min
      ((standardSubgroup cs S).mul_mem hu (simple_mem_standardSubgroup cs hj))
    have h3 := hdesc j hj
    rw [hy, mul_assoc] at h3
    rw [hy] at hlen_y
    omega
  subst hu0
  have hx' : x' = x * (u * wI)⁻¹ := by
    rw [mul_inv_rev, longest_inv cs hwI hmaxI, longest_inv cs hw₀ hmax, ← mul_assoc, hy]
    rw [mul_assoc, longest_mul_self cs hw₀ hmax, mul_one]
  have hx'len : cs.length x' < cs.length x := by
    have h1 := length_mul_of_right_minimal cs hx'min hu
    have h2 := length_mul_simple_of_not_mem cs hαL hwI
    have h3 := hmax _ ((standardSubgroup cs S).mul_mem hwIS (simple_mem_standardSubgroup cs hαS))
    rw [← hy] at h1
    omega
  have hx'K : ∀ z ∈ standardSubgroup cs K, cs.length x' ≤ cs.length (x' * z) :=
    fun z hz => hx'min z (standardSubgroup_mono cs hKS hz)
  have hc' : ∀ g, g ∈ standardSubgroup cs IM ↔ x'⁻¹ * g * x' ∈ standardSubgroup cs K := by
    intro g
    rw [hc, hchat, hx']
    simp only [mul_inv_rev, inv_inv]
    constructor
    · intro h
      simpa [mul_assoc] using h
    · intro h
      simpa [mul_assoc] using h
  have hchain := ih _ (hn ▸ hx'len) x' K IM rfl hx'K hc'
  have hstep : IsRankOneStep cs IL K α (u * wI) :=
    ⟨hαL, hKS, (standardSubgroup cs S).mul_mem hu hwIS, hpos, hinto, honto⟩
  have hxeq : x' * (u * wI) = x := by rw [hx', inv_mul_cancel_right]
  have hlen : cs.length (x' * (u * wI)) = cs.length x' + cs.length (u * wI) :=
    length_mul_of_right_minimal cs hx'min ((standardSubgroup cs S).mul_mem hu hwIS)
  have h := hasReducedRankOneChain_cons cs hstep hchain hlen (by rw [hxeq]; exact hα')
  rwa [hxeq] at h

end

omit [DecidableEq B] in
/-- If the lengths add in `U v` and `s_a` is a right descent of `U`, then `s_a` is not a left
descent of `v`. -/
theorem length_lt_simple_mul_of_length_mul {U v : W} {a : B}
    (hlen : cs.length (U * v) = cs.length U + cs.length v)
    (hdesc : cs.length (U * cs.simple a) < cs.length U) :
    cs.length v < cs.length (cs.simple a * v) := by
  rcases cs.length_simple_mul v a with h | h
  · omega
  · exfalso
    have h1 := cs.length_mul_le (U * cs.simple a) (cs.simple a * v)
    rw [show U * cs.simple a * (cs.simple a * v) = U * v by
      rw [mul_assoc, cs.simple_mul_simple_cancel_left]] at h1
    omega

/-- For the steps of a reduced chain for `x` (the clauses of `HasReducedRankOneChain`), every
`u` with `ℓ(x u) = ℓ(x) + ℓ(u)` and every step `t`: the lengths add in
`x u = (x x_t⁻¹)(x_t u)`, so `s_{a_t}` is not a left descent of `x_t u`. -/
theorem length_lt_simple_mul_mul_of_reducedSteps {x : W} {m : ℕ}
    {Ls : Fin (m + 1) → Finset B} {as : Fin m → B} {gs : Fin m → W} {xs : Fin (m + 1) → W}
    (hstep : ∀ t : Fin m, IsRankOneStep cs (Ls t.castSucc) (Ls t.succ) (as t) (gs t) ∧
        xs t.succ = gs t * xs t.castSucc ∧
        cs.length x = cs.length (x * (xs t.castSucc)⁻¹) + cs.length (xs t.castSucc) ∧
        cs.length (x * (xs t.castSucc)⁻¹ * cs.simple (as t)) <
          cs.length (x * (xs t.castSucc)⁻¹))
    {u : W} (hu : cs.length (x * u) = cs.length x + cs.length u) (t : Fin m) :
    cs.length (xs t.castSucc * u) < cs.length (cs.simple (as t) * (xs t.castSucc * u)) := by
  obtain ⟨-, -, h3, h4⟩ := hstep t
  apply length_lt_simple_mul_of_length_mul cs (U := x * (xs t.castSucc)⁻¹) _ h4
  have h1 := cs.length_mul_le (xs t.castSucc) u
  have h2 := cs.length_mul_le (x * (xs t.castSucc)⁻¹) (xs t.castSucc * u)
  rw [show x * (xs t.castSucc)⁻¹ * (xs t.castSucc * u) = x * u by group] at h2 ⊢
  omega

end Langlands.Group.RelativeWeylIndexing
