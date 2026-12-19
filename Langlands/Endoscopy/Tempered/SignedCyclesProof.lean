import Langlands.Endoscopy.Tempered.SignedCyclesStatement
import Mathlib.Data.Fintype.BigOperators

/-! # Cycle coordinates and parity of a signed permutation -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

universe i x a

section SignedAction

variable {I : Type i} {X : Type x}

/-- The sign `0` leaves an entry unchanged. -/
theorem flipBy_zero (θ : X → X) (y : X) : flipBy θ 0 y = y := by
  simp [flipBy]

/-- For an involution, two successive flips combine by adding their signs in `ZMod 2`. -/
theorem flipBy_flipBy {θ : X → X} (hθ : Function.Involutive θ) (e e' : ZMod 2) (y : X) :
    flipBy θ e (flipBy θ e' y) = flipBy θ (e + e') y := by
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h2 e with rfl | rfl <;> rcases h2 e' with rfl | rfl <;>
    simp [flipBy, h10, h11, hθ y]

/-- The product rule: applying `w_{τ,δ}` after `w_{σ,ε}` gives `w_{στ, δ + ε ∘ τ}`. -/
theorem signedAction_signedAction {θ : X → X} (hθ : Function.Involutive θ)
    (σ τ : Equiv.Perm I) (ε δ : I → ZMod 2) (f : I → X) :
    signedAction θ τ δ (signedAction θ σ ε f) =
      signedAction θ (σ * τ) (fun i => δ i + ε (τ i)) f := by
  funext i
  simp only [signedAction, Equiv.Perm.mul_apply]
  exact flipBy_flipBy hθ _ _ _

/-- The identity permutation with all signs `0` acts trivially. -/
theorem signedAction_one_zero (θ : X → X) (f : I → X) :
    signedAction θ (1 : Equiv.Perm I) 0 f = f := by
  funext i
  simp [signedAction, flipBy_zero]

/-- Every iterate of a signed action is the signed action of the corresponding power of
the permutation, with a sign vector that does not depend on the entries. -/
theorem exists_iterate_signedAction {θ : X → X} (hθ : Function.Involutive θ)
    (σ : Equiv.Perm I) (ε : I → ZMod 2) (n : ℕ) :
    ∃ e : I → ZMod 2, ∀ f : I → X,
      (signedAction θ σ ε)^[n] f = signedAction θ (σ ^ n) e f := by
  induction n with
  | zero =>
    exact ⟨0, fun f => by rw [Function.iterate_zero_apply, pow_zero, signedAction_one_zero]⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨fun i => ε i + e (σ i), fun f => ?_⟩
    rw [Function.iterate_succ_apply', he, signedAction_signedAction hθ, pow_succ]

/-- Twice the order of the permutation is a period of the signed action, for every
involution and every tuple of entries. -/
theorem iterate_signedAction_two_mul_orderOf {θ : X → X} (hθ : Function.Involutive θ)
    (σ : Equiv.Perm I) (ε : I → ZMod 2) (f : I → X) :
    (signedAction θ σ ε)^[2 * orderOf σ] f = f := by
  obtain ⟨e, he⟩ := exists_iterate_signedAction hθ σ ε (orderOf σ)
  rw [two_mul, Function.iterate_add_apply, he, he, pow_orderOf_eq_one,
    signedAction_signedAction hθ, one_mul]
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  have he2 : (fun i => e i + e ((1 : Equiv.Perm I) i)) = 0 := by
    funext i
    rw [Equiv.Perm.one_apply, Pi.zero_apply, h2]
  rw [he2, signedAction_one_zero]

end SignedAction

/-- Cycle coordinates, a uniform period, the product rule, the parity sum and the fixed
labels for a signed permutation of a finite set. -/
theorem signedCycles : SignedCyclesStatement.{i, x, a} := by
  intro I _ σ ε
  classical
  -- The cycles of `σ`, numbered by `Fin n`, with a chosen point `r j` on the cycle `j`.
  let s := Equiv.Perm.SameCycle.setoid σ
  obtain ⟨n, ⟨eQ⟩⟩ : ∃ n : ℕ, Nonempty (Fin n ≃ Quotient s) :=
    ⟨_, ⟨(Finite.equivFin (Quotient s)).symm⟩⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → I, ∀ j, Quotient.mk s (r j) = eQ j :=
    ⟨fun j => (eQ j).out, fun j => Quotient.out_eq _⟩
  -- Every point is periodic, and the cycle `j` has length `m j + 1`.
  have hper : ∀ y : I, 0 < Function.minimalPeriod σ y := by
    intro y
    refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ) ?_
    show (⇑σ)^[orderOf σ] y = y
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  obtain ⟨m, hm⟩ : ∃ m : Fin n → ℕ, ∀ j, m j + 1 = Function.minimalPeriod σ (r j) :=
    ⟨fun j => Function.minimalPeriod σ (r j) - 1, fun j => Nat.sub_add_cancel (hper (r j))⟩
  -- The position `⟨j, k⟩` is the point `σ^k (r j)`.
  obtain ⟨P, hPdef⟩ : ∃ P : (Σ j, Fin (m j + 1)) → I,
      ∀ j (k : Fin (m j + 1)), P ⟨j, k⟩ = (⇑σ)^[(k : ℕ)] (r j) :=
    ⟨fun p => (⇑σ)^[(p.2 : ℕ)] (r p.1), fun _ _ => rfl⟩
  have hsc : ∀ j (t : ℕ), Equiv.Perm.SameCycle σ (r j) ((⇑σ)^[t] (r j)) := by
    intro j t
    rw [Equiv.Perm.iterate_eq_pow]
    exact (Equiv.Perm.SameCycle.refl σ (r j)).pow_right
  have hP : Function.Bijective P := by
    constructor
    · rintro ⟨j, k⟩ ⟨j', k'⟩ h
      rw [hPdef, hPdef] at h
      have h1 := hsc j k
      rw [h] at h1
      have hj : j = j' := by
        apply eQ.injective
        rw [← hr, ← hr]
        exact Quotient.sound (h1.trans (hsc j' k').symm)
      subst hj
      have hk : (k : ℕ) = k' :=
        Function.iterate_injOn_Iio_minimalPeriod
          (show (k : ℕ) ∈ Set.Iio (Function.minimalPeriod σ (r j)) by
            rw [Set.mem_Iio, ← hm j]; exact k.2)
          (show (k' : ℕ) ∈ Set.Iio (Function.minimalPeriod σ (r j)) by
            rw [Set.mem_Iio, ← hm j]; exact k'.2)
          h
      exact congrArg (Sigma.mk j) (Fin.ext hk)
    · intro y
      obtain ⟨j, hj⟩ := eQ.surjective (Quotient.mk s y)
      have hy : Equiv.Perm.SameCycle σ (r j) y := Quotient.exact ((hr j).trans hj)
      obtain ⟨t, ht⟩ := hy.exists_nat_pow_eq
      refine ⟨⟨j, ⟨t % (m j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩, ?_⟩
      rw [hPdef]
      show (⇑σ)^[t % (m j + 1)] (r j) = y
      rw [hm j, Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, ht]
  -- `σ` advances each cycle by one step.
  have hshift : ∀ j (k : Fin (m j + 1)), σ (P ⟨j, k⟩) = P ⟨j, finRotate (m j + 1) k⟩ := by
    intro j k
    rw [hPdef, hPdef, ← Function.iterate_succ_apply' (⇑σ)]
    by_cases h : k = Fin.last (m j)
    · subst h
      rw [finRotate_last, Fin.val_zero, Function.iterate_zero_apply, Fin.val_last]
      show (⇑σ)^[m j + 1] (r j) = r j
      rw [hm j, Function.iterate_minimalPeriod]
    · rw [coe_finRotate_of_ne_last h]
  -- Prefix sums of the signs along each cycle.
  obtain ⟨c, hcdef⟩ : ∃ c : Fin n → ℕ → ZMod 2,
      ∀ j t, c j t = ∑ u ∈ Finset.range t, ε ((⇑σ)^[u] (r j)) :=
    ⟨fun j t => ∑ u ∈ Finset.range t, ε ((⇑σ)^[u] (r j)), fun _ _ => rfl⟩
  have hc0 : ∀ j, c j 0 = 0 := by
    intro j
    rw [hcdef, Finset.sum_range_zero]
  have hcs : ∀ j t, c j (t + 1) = c j t + ε ((⇑σ)^[t] (r j)) := by
    intro j t
    rw [hcdef, hcdef, Finset.sum_range_succ]
  have hsign : ∀ j, ∑ k : Fin (m j + 1), ε (P ⟨j, k⟩) = c j (m j + 1) := by
    intro j
    simp only [hPdef, hcdef]
    exact Fin.sum_univ_eq_sum_range (fun u => ε ((⇑σ)^[u] (r j))) (m j + 1)
  refine ⟨⟨n, m, Equiv.ofBijective P hP, fun j k => c j k, fun j => ∑ k, ε (P ⟨j, k⟩)⟩,
    2 * orderOf σ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- A positive uniform exponent.
    have := orderOf_pos σ
    omega
  · -- Normalization of the changes and the cycle signs.
    intro j
    refine ⟨?_, rfl⟩
    show c j ((0 : Fin (m j + 1)) : ℕ) = 0
    rw [Fin.val_zero, hc0]
  · -- The permutation rotates each cycle.
    intro j k
    exact hshift j k
  · -- The parity sum.
    intro d hd
    have hdit : ∀ (t : ℕ) (y : I), d ((⇑σ)^[t] y) = d y := by
      intro t
      induction t with
      | zero => intro y; rfl
      | succ t ih => intro y; rw [Function.iterate_succ_apply', hd, ih]
    show ∑ i, ε i * d i = ∑ j : Fin n, (∑ k, ε (P ⟨j, k⟩)) * d (P ⟨j, 0⟩)
    calc ∑ i, ε i * d i = ∑ p, ε (P p) * d (P p) := (hP.sum_comp fun i => ε i * d i).symm
      _ = ∑ j, ∑ k, ε (P ⟨j, k⟩) * d (P ⟨j, k⟩) := Fintype.sum_sigma _
      _ = ∑ j : Fin n, (∑ k, ε (P ⟨j, k⟩)) * d (P ⟨j, 0⟩) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hPdef j k, hPdef j 0, hdit, Fin.val_zero, Function.iterate_zero_apply]
  · -- The uniform period, the product rule and the action in cycle coordinates.
    intro X θ hθ f
    refine ⟨iterate_signedAction_two_mul_orderOf hθ σ ε f,
      fun τ δ => signedAction_signedAction hθ σ τ ε δ f, ?_⟩
    intro j k
    show flipBy θ (c j k) (flipBy θ (ε (P ⟨j, k⟩)) (f (σ (P ⟨j, k⟩)))) =
      if k = Fin.last (m j) then
        flipBy θ (∑ k, ε (P ⟨j, k⟩)) (flipBy θ (c j ((0 : Fin (m j + 1)) : ℕ)) (f (P ⟨j, 0⟩)))
      else flipBy θ (c j (finRotate (m j + 1) k : ℕ)) (f (P ⟨j, finRotate (m j + 1) k⟩))
    rw [flipBy_flipBy hθ (c j k), hshift j k]
    split_ifs with h
    · subst h
      rw [finRotate_last, Fin.val_zero, hc0, flipBy_zero, hsign, hPdef j (Fin.last (m j)),
        Fin.val_last, ← hcs]
    · rw [coe_finRotate_of_ne_last h, hcs, hPdef j k]
  · -- Labels fixed by the signed permutation.
    intro A D hD b hb j
    have hb' : ∀ y, flipBy D (ε y) (b (σ y)) = b y := fun y => congrFun hb y
    have key : ∀ t, flipBy D (c j t) (b ((⇑σ)^[t] (r j))) = b (r j) := by
      intro t
      induction t with
      | zero => rw [hc0, flipBy_zero, Function.iterate_zero_apply]
      | succ t ih =>
        rw [hcs, ← flipBy_flipBy hD, Function.iterate_succ_apply', hb']
        exact ih
    have hP0 : P ⟨j, 0⟩ = r j := by
      rw [hPdef, Fin.val_zero, Function.iterate_zero_apply]
    refine ⟨fun k => ?_, fun hs => ?_⟩
    · show flipBy D (c j k) (b (P ⟨j, k⟩)) = b (P ⟨j, 0⟩)
      rw [hPdef j k, hP0]
      exact key k
    · have hs' : c j (m j + 1) ≠ 0 := by
        rw [← hsign]
        exact hs
      have h := key (Function.minimalPeriod σ (r j))
      rw [Function.iterate_minimalPeriod, ← hm j] at h
      show D (b (P ⟨j, 0⟩)) = b (P ⟨j, 0⟩)
      rw [hP0]
      simpa [flipBy, hs'] using h

end Langlands.Endoscopy.Tempered
