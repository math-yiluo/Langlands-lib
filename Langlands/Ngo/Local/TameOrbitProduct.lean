import Langlands.Ngo.Local.TameLeadingProof
import Langlands.Ngo.Local.TameTorusQuotient
import Mathlib.GroupTheory.Complement

/-! # Products over inertia orbits in a tame norm -/

noncomputable section
universe u v w t

namespace Langlands.Ngo.Local
open Langlands.LocalField.TameLaurent Multiplicative

set_option maxHeartbeats 800000

variable {G : Type t} [Group G]

/-- Evaluate a product by choosing representatives for the right cosets of a
cyclic subgroup, with the identity representing the distinguished coset. -/
theorem cyclic_product [Fintype G] (h : G) {n : ℕ} (hn : orderOf h = n)
    {M : Type*} [CommMonoid M] (f : G → M)
    (ho : ∀ g, g ∉ Subgroup.zpowers h → ∏ i ∈ Finset.range n, f (h⁻¹ ^ i * g) = 1) :
    ∏ g, f g = ∏ i ∈ Finset.range n, f (h⁻¹ ^ i) := by
  classical
  let H := Subgroup.zpowers h⁻¹
  obtain ⟨T, ht, he⟩ := H.exists_isComplement_right 1
  let t : T := ⟨1, he⟩
  let e : H × T ≃ G := Equiv.ofBijective (fun p => p.1.val * p.2.val) ht
  let u : Fin (orderOf h⁻¹) ≃ H := finEquivZPowers (isOfFinOrder_of_finite _)
  have hr (g : T) : ∏ k : H, f (k.val * g.val) =
      ∏ i ∈ Finset.range n, f (h⁻¹ ^ i * g.val) := by
    rw [← Equiv.prod_comp u]
    change ∏ i : Fin (orderOf h⁻¹), f (h⁻¹ ^ i.val * g.val) = _
    rw [Fin.prod_univ_eq_prod_range (fun i => f (h⁻¹ ^ i * g.val)), orderOf_inv, hn]
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Finset.prod_comm]
  rw [Fintype.prod_eq_single t]
  · change ∏ k : H, f (k.val * t.val) = _
    simpa [t] using hr t
  · intro g hg
    change ∏ k : H, f (k.val * g.val) = 1
    rw [hr]
    apply ho
    intro hmem
    have h' : g.val ∈ H := by simpa [H] using hmem
    have eq : e (⟨g.val, h'⟩, t) = e (1, g) := by
      change g.val * 1 = (1 : G) * g.val
      simp
    exact hg (congrArg Prod.snd (e.injective eq)).symm

private theorem product_powers {M : Type*} [CommGroup M] (a : M) (r : ℕ → ℤ) (n : ℕ) :
    (∏ j ∈ Finset.range n, a ^ r j) = a ^ (∑ j ∈ Finset.range n, r j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, zpow_add]

variable {K : Type u} {L : Type v} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] {c : Coordinates K L}
  {ζ : Kˣ} {σ : L ≃ₐ[LaurentSeries K] L}
  {X : Type w} [AddCommGroup X] {s : Module.End ℤ X}
  {h : G} {a : G → Lˣ} {B : G → X →ₗ[ℤ] ℤ}

private theorem orbit_rotation (hσ : IsGenerator c ζ σ)
    (ha : ∀ g, a (h * g) = Units.map σ.toMonoidHom (a g)) (g : G) (i : ℕ) :
    tameOrder c (a (h⁻¹ ^ i * g)) = tameOrder c (a g) ∧
    tameLeading c (a (h⁻¹ ^ i * g)) =
      ζ ^ (-(i : ℤ) * (tameOrder c (a g)).toAdd) * tameLeading c (a g) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh := tame_rotation hσ (a (h⁻¹ ^ (i + 1) * g))
    rw [← ha, pow_succ' h⁻¹, mul_assoc h⁻¹, ← mul_assoc h, mul_inv_cancel, one_mul] at hh
    rw [pow_succ' h⁻¹, mul_assoc h⁻¹]
    have hd := hh.1.symm.trans ih.1
    refine ⟨hd, ?_⟩
    apply mul_left_cancel (a := ζ ^ (tameOrder c (a g)).toAdd)
    rw [hd] at hh
    rw [← hh.2, ih.2, ← mul_assoc, ← zpow_add]
    congr 2
    push_cast
    ring

private theorem orbit_pairing (hB : ∀ g x, B (h * g) (s x) = B g x)
    (g : G) (x : X) (i : ℕ) : B (h⁻¹ ^ i * g) x = B g ((s ^ i) x) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [← hB, pow_succ' h⁻¹, mul_assoc h⁻¹, ← mul_assoc h, mul_inv_cancel, one_mul, ih,
      pow_succ, Module.End.mul_apply]

/-- The order and leading coefficient of a product over one inertia orbit. -/
theorem orbit_terms (hσ : IsGenerator c ζ σ)
    (ha : ∀ g, a (h * g) = Units.map σ.toMonoidHom (a g))
    (hB : ∀ g x, B (h * g) (s x) = B g x) (g : G) (x : X) (n : ℕ) :
    let m := (tameOrder c (a g)).toAdd
    let p := ∏ i ∈ Finset.range n, a (h⁻¹ ^ i * g) ^ B (h⁻¹ ^ i * g) x
    tameOrder c p = tameOrder c (a g) ^ B g (cyclicSum s n x) ∧
    tameLeading c p = ζ ^ (m * B g (cyclicWeight s n x)) *
      tameLeading c (a g) ^ B g (cyclicSum s n x) := by
  dsimp only
  constructor
  · simp only [map_prod, map_zpow, (orbit_rotation hσ ha g _).1, orbit_pairing hB,
      product_powers, cyclicSum, LinearMap.sum_apply, map_sum]
  · simp only [map_prod, map_zpow, (orbit_rotation hσ ha g _).2, orbit_pairing hB, mul_zpow,
      ← zpow_mul, Finset.prod_mul_distrib, product_powers, cyclicSum, LinearMap.sum_apply, map_sum]
    congr 2
    have hw (i : ℕ) : B g ((i • s ^ i) x) = (i : ℤ) * B g ((s ^ i) x) := by
      change B g (i • (s ^ i) x) = _
      rw [map_nsmul, nsmul_eq_mul]
    simp only [cyclicWeight, LinearMap.neg_apply, LinearMap.sum_apply, hw,
      map_neg, map_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- A parameter on a single branch gives the corresponding cocharacter class
under the tame description of the loop group. -/
theorem tameRepresents_deckNorm [Fintype G] (hσ : IsGenerator c ζ σ)
    (ha : ∀ g, a (h * g) = Units.map σ.toMonoidHom (a g))
    (hB : ∀ g x, B (h * g) (s x) = B g x)
    (hn : orderOf h = Module.finrank (LaurentSeries K) L)
    (h1 : (tameOrder c (a 1)).toAdd = 1)
    (ho : ∀ g, g ∉ Subgroup.zpowers h → tameOrder c (a g) = 1)
    (p : Multiplicative X →* Lˣ) (hp : ∀ x, p (ofAdd x) = ∏ g, a g ^ B g x) :
    tameRepresents c ζ s p (B 1) := by
  let n := Module.finrank (LaurentSeries K) L
  constructor
  · intro x
    rw [hp, map_prod, cyclic_product h hn (fun g => tameOrder c (a g ^ B g x))]
    · rw [← map_prod]
      have ht := (orbit_terms hσ ha hB 1 x n).1
      simp only [mul_one] at ht
      rw [ht]
      simp [h1, n]
    · intro g hg
      rw [← map_prod, (orbit_terms hσ ha hB g x n).1, ho g hg, one_zpow]
  · intro x hx
    rw [hp, map_prod, cyclic_product h hn (fun g => tameLeading c (a g ^ B g x))]
    · rw [← map_prod]
      have ht := (orbit_terms hσ ha hB 1 x n).2
      simp only [mul_one] at ht
      rw [ht, hx, h1, one_mul, map_zero, zpow_zero, mul_one]
    · intro g hg
      rw [← map_prod, (orbit_terms hσ ha hB g x n).2, hx, ho g hg]
      simp

end Langlands.Ngo.Local
