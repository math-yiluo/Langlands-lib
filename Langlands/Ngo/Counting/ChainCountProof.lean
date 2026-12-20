import Langlands.Ngo.Counting.ChainCount
import Langlands.Ngo.Counting.TorusKernelProof
import Langlands.Ngo.Counting.TwoOrbitMassProof
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring

/-! # Frobenius displacements and the twisted mass of a chain -/

open Langlands.GroupoidCardinality Multiplicative

namespace Langlands.Ngo.Counting

universe u v t w

namespace ChainCount

variable {P : Type v} [CommGroup P] {M : Type t}
    {σ : P ≃* P} {τ : M ≃ M} {c : P →* Multiplicative ℤ} {split : Bool}
    {r : P → M} {z : Multiplicative ℤ → M} {s : P}

private lemma periodic_translation (hc : ∀ p, c (σ p) = c p)
    (hr : ∀ g, τ (r g) = r (σ g * s)) (hinj : Function.Injective r)
    (hper : ∃ n : ℕ, 0 < n ∧ (τ : M → M)^[n] (r 1) = r 1) : (c s).toAdd = 0 := by
  have iter (n : ℕ) : ∃ g, (τ : M → M)^[n] (r 1) = r g ∧
      (c g).toAdd = (n : ℤ) * (c s).toAdd := by
    induction n with
    | zero => exact ⟨1, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨g, hg, hi⟩ := ih
      refine ⟨σ g * s, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hg, hr]
      · rw [map_mul, hc, toAdd_mul, hi, Nat.cast_succ, add_mul, one_mul]
  obtain ⟨n, hn, h⟩ := hper
  obtain ⟨g, hg, hi⟩ := iter n
  rw [hinj (hg.symm.trans h), map_one, toAdd_one] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (by omega)

-- The origin node lies on the lines of indices zero and minus one.
private lemma node_origin [MulAction P M]
    (hc : ∀ p, c (σ p) = if split then c p else (c p)⁻¹)
    (horb : TwoOrbits c r z) (hinc : PreservesChainIncidence c r z τ)
    (hr : ∀ g, τ (r g) = r (σ g * s)) (hinj : Function.Injective z) :
    τ (z 1) = z (if split then c s else c s * ofAdd (1 : ℤ)) := by
  obtain ⟨g, hg⟩ := horb.onto (ofAdd (1 : ℤ))⁻¹
  have h₀ := hinc 1 _ (hr 1) 1 (.inl (map_one c).symm)
  have h₁ := hinc g _ (hr g) 1 (.inr (by rw [hg, inv_mul_cancel]))
  rw [map_one, one_mul] at h₀
  simp only [map_mul, hc, hg] at h₁
  cases split <;> simp only [Bool.false_eq_true, ↓reduceIte] at h₁ ⊢ <;>
    rcases h₀ with h | h <;> try exact h
  all_goals
    rcases h₁ with e | e <;>
      have a := congrArg toAdd (hinj (h.symm.trans e)) <;>
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at a <;> omega

private lemma regular_fixed (hc : ∀ p, c (σ p) = if split then c p else (c p)⁻¹)
    (honto : Function.Surjective c) (hr : ∀ g, τ (r g) = r (σ g * s))
    (hinj : Function.Injective r) (hzero : split = true → (c s).toAdd = 0)
    (hLang : ∀ p, c p = 1 → ∃ a, c a = 1 ∧ a * (σ a)⁻¹ = p) :
    (∃ g, τ (r g) = r g) ↔ (c s).toAdd % 2 = 0 := by
  constructor
  · rintro ⟨g, hg⟩
    rw [hr] at hg
    have e := congrArg toAdd (congrArg c (hinj hg))
    rw [map_mul, hc] at e
    split at e <;> simp only [toAdd_mul, toAdd_inv] at e <;> omega
  · intro heven
    obtain ⟨g, hg⟩ := honto (ofAdd ((c s).toAdd / 2))
    have line : c (σ g * s) = c g := by
      rw [map_mul, hc, hg]
      apply toAdd.injective
      split
      · rename_i hs
        simp [hzero hs]
      · simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
        omega
    obtain ⟨a, _, ha⟩ := hLang (σ g * s * g⁻¹) (by rw [map_mul, line, map_inv, mul_inv_cancel])
    refine ⟨a * g, ?_⟩
    rw [hr, map_mul, mul_assoc, mul_comm (σ a), (mul_inv_eq_mul_inv_iff_mul_eq_mul.mp ha).symm]

private lemma node_fixed [MulAction P M] (he : ∀ p m, τ (p • m) = σ p • τ m)
    (hc : ∀ p, c (σ p) = (c p)⁻¹) (horb : TwoOrbits c r z)
    (hinj : Function.Injective z) (hz : τ (z 1) = z (c s * ofAdd (1 : ℤ))) :
    (∃ j, τ (z j) = z j) ↔ (c s).toAdd % 2 ≠ 0 := by
  have act (j) : τ (z j) = z (j⁻¹ * (c s * ofAdd (1 : ℤ))) := by
    obtain ⟨g, rfl⟩ := horb.onto j
    have e : g • z 1 = z (c g) := by rw [horb.quotient, mul_one]
    rw [← e, he, hz, horb.quotient, hc]
  constructor
  · rintro ⟨j, hj⟩
    rw [act] at hj
    have e := congrArg toAdd (hinj hj)
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at e
    omega
  · intro hodd
    refine ⟨ofAdd (((c s).toAdd + 1) / 2), ?_⟩
    rw [act]
    apply congrArg z
    apply toAdd.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
    omega

variable {K : Type w} [Field K]

-- Invariance under inversion makes the character trivial on doubles.
private lemma parity_character (χ : Multiplicative ℤ →* Kˣ)
    (hinv : ∀ j, χ j⁻¹ = χ j) (hne : χ (ofAdd (1 : ℤ)) ≠ 1) :
    ∀ j, (χ j : K) = if j.toAdd % 2 = 0 then 1 else -1 := by
  have doubles (j) : χ (j * j) = 1 := by
    calc
      χ (j * j) = χ j * χ j⁻¹ := by rw [map_mul, hinv]
      _ = 1 := by rw [map_inv, mul_inv_cancel]
  have generator : (χ (ofAdd (1 : ℤ)) : K) = -1 := by
    apply (sq_eq_one_iff.mp _).resolve_left (fun h => hne (Units.ext h))
    rw [sq, ← Units.val_mul, ← map_mul, doubles, Units.val_one]
  intro j
  let b := ofAdd (j.toAdd / 2)
  split
  · have e : j = b * b := by
      apply toAdd.injective
      simp only [b, toAdd_mul, toAdd_ofAdd]
      omega
    rw [e, doubles, Units.val_one]
  · have e : j = b * b * ofAdd (1 : ℤ) := by
      apply toAdd.injective
      simp only [b, toAdd_mul, toAdd_ofAdd]
      omega
    rw [e, map_mul, doubles, one_mul, generator]

private lemma scaled_sum [CharZero K] (q : ℕ) (hq : 1 < q)
    (i : Multiplicative ℤ) (hzero : split = true → i.toAdd = 0)
    (χ : Multiplicative ℤ →* Kˣ) (hinv : split = false → ∀ j, χ j⁻¹ = χ j)
    (hne : split = false → χ (ofAdd (1 : ℤ)) ≠ 1) :
    let n := if split then q - 1 else q + 1
    let d := if split then i else i * ofAdd (1 : ℤ)
    (n : K) * ((χ i⁻¹ : K) + (χ d⁻¹ : K) / (n : K)) =
      if i.toAdd % 2 = 0 then (q : K) else -(q : K) := by
  intro n d
  have hn : (n : K) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    unfold n
    split <;> omega
  rw [mul_add, mul_div_cancel₀ _ hn]
  unfold n d
  cases split
  · have hχ := parity_character χ (hinv rfl) (hne rfl)
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, hinv rfl,
      hχ, toAdd_mul, toAdd_ofAdd]
    split_ifs <;> first | omega | ring
  · have hi : i = 1 := toAdd.injective (hzero rfl)
    simp [hi, Nat.cast_sub hq.le]

end ChainCount

open ChainCount

/-- Ngô 8.1.15 on geometric points and the fixed regular point case of the count. -/
theorem chainCount : ChainCountStatement.{u, v, t, w} := by
  intro k _ _ P _ M _ σ τ he c split coord hc r z horb hinc s hs hper
  obtain ⟨hLang, hfinite, hcard⟩ := torusKernel k P _ c σ split coord
  have hr : ∀ g, τ (r g) = r (σ g * s) := by
    intro g
    have e : g • r 1 = r g := by rw [horb.regular, mul_one]
    rw [← e, he, hs, horb.regular]
  have ir : Function.Injective r := fun _ _ h => Sum.inl.inj (horb.partition.1 h)
  have iz : Function.Injective z := fun _ _ h => Sum.inr.inj (horb.partition.1 h)
  have hzero : split = true → (c s).toAdd = 0 := by
    intro h
    exact periodic_translation (by simpa [h] using hc) hr ir hper
  have hz := node_origin hc horb hinc hr iz
  have reg := regular_fixed hc horb.onto hr ir hzero hLang
  refine ⟨hzero, hz, reg, ?_, ?_⟩
  · intro h
    exact node_fixed he (by simpa [h] using hc) horb iz (by simpa [h] using hz)
  obtain ⟨h, x, y, _, hx, _, hy, _, _, _, _, hmass⟩ :=
    twoOrbitMass P M σ τ he _ c r z horb hLang hfinite s _ hs hz
  refine ⟨h, ?_⟩
  intro K _ _ χ hχ hne mass
  have hinv (hsp : split = false) (j) : χ j⁻¹ = χ j := by
    obtain ⟨p, rfl⟩ := horb.onto j
    simpa [hc, hsp] using hχ p
  have result : mass = if (c s).toAdd % 2 = 0 then (Nat.card k : K) else -(Nat.card k : K) := by
    unfold mass
    rw [hmass]
    simp only [twistWeight, MonoidHom.comp_apply, hx, hy, map_inv c, hcard]
    exact scaled_sum (Nat.card k) Finite.one_lt_card (c s) hzero χ hinv hne
  exact ⟨result, fun hreg => result.trans (ite_eq_left (reg.mp hreg))⟩

end Langlands.Ngo.Counting
