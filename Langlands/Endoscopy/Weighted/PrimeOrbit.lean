import Langlands.Endoscopy.Weighted.PrimeDescent
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Weighted point counts for a prime power action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PrimeDescent
open Filter Function

universe u

variable {A : Type u} [Fintype A] {σ : Function.End A}
  {ℓ n : ℕ} {B : Submodule ℤ ℂ}

private theorem fiber_card {I : Type*} (q : A → I) (h : ∀ a, q (σ a) = q a)
    [Fact ℓ.Prime] (hs : σ ^ (ℓ ^ n) = 1) (i : I) :
    Nat.card {a : A // q a = i} ≡
      Nat.card {a : fixedPoints σ // q a.val = i} [MOD ℓ] := by
  classical
  let S := {a : A // q a = i}
  let τ : Function.End S := fun a => ⟨σ a.val, (h a.val).trans a.property⟩
  have hp (k : ℕ) (a : S) : ((τ ^ k) a).val = (σ ^ k) a.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact congrArg σ ih
  have ht : τ ^ (ℓ ^ n) = 1 := by
    funext a
    apply Subtype.ext
    rw [hp, hs]
    rfl
  let e : fixedPoints τ ≃ {a : fixedPoints σ // q a.val = i} :=
    { toFun := fun a => ⟨⟨a.val.val, congrArg Subtype.val a.property⟩, a.val.property⟩
      invFun := fun a => ⟨⟨a.val.val, a.property⟩, Subtype.ext a.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Equiv.Perm.card_fixedPoints_modEq ht

/-- On a finite set carrying a weight invariant under an endomorphism of
prime power order, the nonfixed part of the sum lies in `ℓ • B`. -/
theorem weighted_fixed [Fact ℓ.Prime] (hs : σ ^ (ℓ ^ n) = 1)
    [Fintype (fixedPoints σ)] (w : A → ℂ) (h : ∀ a, w (σ a) = w a) (hw : ∀ a, w a ∈ B) :
    ∃ b ∈ B, (∑ a, w a) - (∑ a : fixedPoints σ, w a.val) = ℓ • b := by
  classical
  let I := Set.range w
  let q : A → I := Set.rangeFactorization w
  let r : fixedPoints σ → I := fun a => q a.val
  have hq (a : A) : q (σ a) = q a := Subtype.ext (h a)
  have aux (i : I) : ∃ b ∈ B,
      (∑ a : {a // q a = i}, w a.val) -
        (∑ a : {a // r a = i}, w a.val.val) = ℓ • b := by
    have hh : Nat.card {a // q a = i} ≡ Nat.card {a // r a = i} [MOD ℓ] :=
      fiber_card q hq hs i
    obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp hh.symm
    have hi : i.val ∈ B := by
      obtain ⟨a, ha⟩ := i.property
      exact ha ▸ hw a
    refine ⟨k • i.val, B.smul_mem k hi, ?_⟩
    have h₁ (a : {a // q a = i}) : w a.val = i.val := congrArg Subtype.val a.property
    have h₂ (a : {a // r a = i}) : w a.val.val = i.val := congrArg Subtype.val a.property
    have hk' : (Nat.card {a // q a = i} : ℂ) - Nat.card {a // r a = i} = (ℓ : ℂ) * k := by
      exact_mod_cast hk
    simp only [h₁, h₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zsmul_eq_mul,
      ← Nat.card_eq_fintype_card, ← sub_mul, hk', mul_assoc]
  choose b hb he using aux
  refine ⟨∑ i, b i, Submodule.sum_mem _ (fun i _ => hb i), ?_⟩
  rw [← Fintype.sum_fiberwise q w, ← Fintype.sum_fiberwise r (fun a => w a.val),
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => he i

/-- A finite weighted count and its fixed point count. The acting map
can have any order dividing a power of `ℓ`. -/
structure OrbitSum (B : Submodule ℤ ℂ) (ℓ : ℕ) where
  points : Type u
  [finite : Fintype points]
  frobenius : Function.End points
  power : ∃ n : ℕ, frobenius ^ (ℓ ^ n) = 1
  weight : points → ℂ
  invariant (a : points) : weight (frobenius a) = weight a
  mem (a : points) : weight a ∈ B

attribute [instance] OrbitSum.finite

namespace OrbitSum
variable (X : OrbitSum B ℓ)

def total : ℂ := ∑ a, X.weight a

def fixed : ℂ :=
  let := Fintype.ofFinite (fixedPoints X.frobenius)
  ∑ a : fixedPoints X.frobenius, X.weight a.val

theorem fixed_eq {Y : Type*} [Fintype Y] (w : Y → ℂ)
    (e : Y ≃ fixedPoints X.frobenius) (he : ∀ y, w y = X.weight (e y).val) :
    X.fixed = ∑ y, w y := by
  let := Fintype.ofFinite (fixedPoints X.frobenius)
  exact (Fintype.sum_equiv e w (fun a => X.weight a.val) he).symm

theorem error (hp : ℓ.Prime) : ∃ b ∈ B, X.total - X.fixed = ℓ • b := by
  have : Fact ℓ.Prime := ⟨hp⟩
  let := Fintype.ofFinite (fixedPoints X.frobenius)
  obtain ⟨n, hn⟩ := X.power
  exact weighted_fixed hn X.weight X.invariant X.mem

end OrbitSum

/-- Only the subgroup containing the weights has to be uniform in `ℓ`. -/
theorem of_orbit_sums {f : ℕ → ℂ} {x : ℂ} (hB : B.FG)
    (h : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → ∃ X : OrbitSum.{u} B ℓ, X.total = f ℓ ∧ X.fixed = x) :
    PrimeDescent f x := by
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with ℓ h hp
  obtain ⟨X, he, hd⟩ := h hp
  refine ⟨1, Nat.coprime_one_right _, ?_⟩
  rw [one_smul, ← he, ← hd]
  exact X.error hp

end Langlands.Endoscopy.Weighted.PrimeDescent
