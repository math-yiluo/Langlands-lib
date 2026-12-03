import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.End
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-! # Lifting fixed points through a product of subgroups -/

universe u v

open scoped BigOperators

namespace Langlands.GroupTheory

/-- A fixed element of the set product of two stable subgroups admits fixed factors
if raising to the order of the acting group is bijective on their abelian intersection. -/
def FixedProductLiftingStatement : Prop :=
  ∀ (Θ : Type u) [Group Θ] [Finite Θ] (M : Type v) [Group M]
    (σ : Θ →* MulAut M) (A B : Subgroup M),
    (∀ s : Θ, ∀ {g}, g ∈ A → σ s g ∈ A) →
    (∀ s : Θ, ∀ {g}, g ∈ B → σ s g ∈ B) →
    (∀ k l : ↥(A ⊓ B), k * l = l * k) →
    Function.Bijective (fun k : ↥(A ⊓ B) => k ^ Nat.card Θ) →
    ∀ a ∈ A, ∀ b ∈ B, (∀ s : Θ, σ s (a * b) = a * b) →
      ∃ a' ∈ A, ∃ b' ∈ B,
        (∀ s : Θ, σ s a' = a') ∧ (∀ s : Θ, σ s b' = b') ∧ a' * b' = a * b

theorem fixedProductLifting : FixedProductLiftingStatement.{u, v} := by
  intro Θ _ _ M _ σ A B hA hB hcomm hpow a ha b hb hfix
  classical
  let : Fintype Θ := Fintype.ofFinite Θ
  let D := A ⊓ B
  let : CommGroup D := { (inferInstance : Group D) with mul_comm := hcomm }
  let act (s : Θ) : D →* D :=
    { toFun := fun k => ⟨σ s k, ⟨hA s k.2.1, hB s k.2.2⟩⟩
      map_one' := Subtype.ext (map_one (σ s))
      map_mul' := fun k l => Subtype.ext (map_mul (σ s) (k : M) (l : M)) }
  have heq (s : Θ) : a⁻¹ * σ s a = b * (σ s b)⁻¹ := by
    have hs : σ s a * σ s b = a * b := (map_mul (σ s) a b).symm.trans (hfix s)
    calc
      a⁻¹ * σ s a = a⁻¹ * (σ s a * σ s b) * (σ s b)⁻¹ := by group
      _ = b * (σ s b)⁻¹ := by rw [hs, ← mul_assoc, inv_mul_cancel, one_mul]
  let δ (s : Θ) : D :=
    ⟨a⁻¹ * σ s a, A.mul_mem (A.inv_mem ha) (hA s ha),
      by rw [heq s]; exact B.mul_mem hb (B.inv_mem (hB s hb))⟩
  have hcoc (s t : Θ) : δ (s * t) = δ s * act s (δ t) := by
    apply Subtype.ext
    change a⁻¹ * σ (s * t) a = (a⁻¹ * σ s a) * σ s (a⁻¹ * σ t a)
    rw [map_mul σ, MulAut.mul_apply, map_mul, map_inv]
    group
  let N := ∏ t : Θ, δ t
  have hN (s : Θ) : N = δ s ^ Nat.card Θ * act s N := by
    calc
      N = ∏ t : Θ, δ (s * t) :=
        (Fintype.prod_equiv (Equiv.mulLeft s) (fun t => δ (s * t)) δ (fun _ => rfl)).symm
      _ = ∏ t : Θ, δ s * act s (δ t) := by simp only [hcoc]
      _ = δ s ^ Nat.card Θ * act s N := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_prod,
          Nat.card_eq_fintype_card]
  obtain ⟨k, hk⟩ := hpow.surjective N
  change k ^ Nat.card Θ = N at hk
  have hsk (s : Θ) : δ s * act s k = k := by
    apply hpow.injective
    change (δ s * act s k) ^ Nat.card Θ = k ^ Nat.card Θ
    rw [mul_pow, ← map_pow, hk, ← hN]
  have ha' (s : Θ) : σ s (a * (k : M)) = a * (k : M) := by
    rw [map_mul]
    have hsk' : (a⁻¹ * σ s a) * σ s (k : M) = (k : M) := congrArg Subtype.val (hsk s)
    calc
      σ s a * σ s (k : M) = a * ((a⁻¹ * σ s a) * σ s (k : M)) := by group
      _ = a * (k : M) := congrArg (a * ·) hsk'
  have hab : (a * (k : M)) * ((k : M)⁻¹ * b) = a * b := by group
  refine ⟨a * (k : M), A.mul_mem ha k.2.1, (k : M)⁻¹ * b,
    B.mul_mem (B.inv_mem k.2.2) hb, ha', ?_, hab⟩
  intro s
  apply mul_left_cancel (a := a * (k : M))
  calc
    (a * (k : M)) * σ s ((k : M)⁻¹ * b) = σ s ((a * (k : M)) * ((k : M)⁻¹ * b)) := by
      rw [map_mul (σ s) (a * (k : M)), ha']
    _ = (a * (k : M)) * ((k : M)⁻¹ * b) := by rw [hab, hfix]

end Langlands.GroupTheory
