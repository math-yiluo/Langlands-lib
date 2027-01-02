import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Group

/-! # Conjugacy by averaging discrepancies over a finite quotient -/

namespace Langlands.Endoscopy.Weighted.Facet.CoverComparison

variable {M H W A : Type*} [Group M] [Group H] [Group W] [Finite W] [CommGroup A]
  (q : M →* W) (t : A →* H) (u v : M →* H)

private theorem conj_action (ht : Function.Injective t)
    (hn : ∀ x a, v x * t a * (v x)⁻¹ ∈ t.range) :
    ∃ f : M → A →* A, ∀ x a, t (f x a) = v x * t a * (v x)⁻¹ := by
  choose f hf using hn
  refine ⟨fun x => ⟨⟨f x, ht ?_⟩, fun a b => ht ?_⟩, hf⟩
  · simp only [hf, map_one, mul_one, mul_inv_cancel]
  · change t (f x (a * b)) = t (f x a * f x b)
    rw [map_mul, hf, hf, hf, map_mul]; group

/-- Two homomorphisms agreeing on a kernel and differing in an
abelian subgroup are conjugate when the second normalizes that subgroup and the
quotient order acts bijectively on it. -/
theorem average (hq : Function.Surjective q) (ht : Function.Injective t)
    (hp : Function.Bijective (fun a : A => a ^ Nat.card W))
    (hn : ∀ x a, v x * t a * (v x)⁻¹ ∈ t.range)
    (hk : ∀ x, q x = 1 → u x = v x)
    (hd : ∀ x, u x * (v x)⁻¹ ∈ t.range) :
    ∃ b ∈ t.range, ∀ x, u x = b * v x * b⁻¹ := by
  let := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card] at hp
  obtain ⟨f, hf⟩ := conj_action t v ht hn
  choose d h using hd
  choose s hs using hq
  have same {x y : M} (e : q x = q y) : d x = d y := by
    have hxy := hk (x⁻¹ * y) (by rw [map_mul, map_inv, e, inv_mul_cancel])
    rw [map_mul, map_mul, map_inv, map_inv] at hxy
    apply ht
    rw [h, h]
    have hy : u y = u x * ((v x)⁻¹ * v y) := by rw [← hxy, mul_inv_cancel_left]
    rw [hy]; group
  have der (x y : M) : d (x * y) = d x * f x (d y) := by
    apply ht
    rw [map_mul, h, hf, h, h, map_mul, map_mul]; group
  let a := ∏ w : W, d (s w)
  obtain ⟨b, hb⟩ := hp.surjective a
  change b ^ Fintype.card W = a at hb
  refine ⟨t b, ⟨b, rfl⟩, fun x => ?_⟩
  have hprod : a = d x ^ Fintype.card W * f x a := by
    calc
      a = ∏ w : W, d (s (q x * w)) :=
        (Equiv.prod_comp (Equiv.mulLeft (q x)) (fun w => d (s w))).symm
      _ = ∏ w : W, d x * f x (d (s w)) := Finset.prod_congr rfl fun w _ => by
        rw [← der]; exact same (by rw [hs, map_mul, hs])
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_prod]
  have hb' : b = d x * f x b := by
    apply hp.injective
    change b ^ Fintype.card W = (d x * f x b) ^ Fintype.card W
    rw [mul_pow, ← map_pow, hb]; exact hprod
  have htb := congrArg t hb'
  rw [map_mul, h, hf] at htb
  calc
    u x = (u x * (v x)⁻¹ * (v x * t b * (v x)⁻¹)) * v x * (t b)⁻¹ := by group
    _ = _ := by rw [← htb]

/-- If every invariant homomorphism on the abelian subgroup is trivial, averaging
the conjugates also makes its centralizer of the image trivial. -/
theorem centralizer (hq : Function.Surjective q) (ht : Function.Injective t)
    (hp : Function.Injective (fun a : A => a ^ Nat.card W))
    (hn : ∀ x a, v x * t a * (v x)⁻¹ ∈ t.range)
    (hk : ∀ x, q x = 1 → ∀ a, v x * t a = t a * v x)
    (hgen : ∀ N : A →* A, (∀ x a b, t b = v x * t a * (v x)⁻¹ → N b = N a) →
      ∀ a, N a = 1)
    {b : H} (hb : b ∈ t.range) (hc : ∀ x, v x * b = b * v x) : b = 1 := by
  let := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card] at hp
  obtain ⟨f, hf⟩ := conj_action t v ht hn
  choose s hs using hq
  have same {x y : M} (e : q x = q y) (a : A) : f x a = f y a := by
    have hxy := hk (x⁻¹ * y) (by rw [map_mul, map_inv, e, inv_mul_cancel]) a
    rw [map_mul, map_inv] at hxy
    apply ht
    rw [hf, hf]
    calc
      _ = v x * (t a * ((v x)⁻¹ * v y)) * (v y)⁻¹ := by group
      _ = _ := by rw [← hxy]; group
  let N : A →* A := {
    toFun := fun a => ∏ w : W, f (s w) a
    map_one' := by simp
    map_mul' := fun a b => by simp only [map_mul, Finset.prod_mul_distrib] }
  have he (x : M) (a b : A) (h : t b = v x * t a * (v x)⁻¹) : N b = N a := by
    calc
      N b = ∏ w : W, f (s (w * q x)) a := by
        apply Finset.prod_congr rfl
        intro w _
        rw [same (x := s (w * q x)) (y := s w * x) (by rw [hs, map_mul, hs])]
        apply ht
        rw [hf, hf, h, map_mul]; group
      _ = N a := Equiv.prod_comp (Equiv.mulRight (q x)) (fun w => f (s w) a)
  obtain ⟨c, rfl⟩ := hb
  suffices c = 1 by rw [this, map_one]
  apply hp
  have hfix (x : M) : f x c = c := ht (by rw [hf, hc, mul_inv_cancel_right])
  change c ^ Fintype.card W = (1 : A) ^ Fintype.card W
  rw [one_pow, ← hgen N he c]
  change _ = ∏ w : W, f (s w) c
  simp only [hfix, Finset.prod_const, Finset.card_univ]

variable {Δ : Type*} [Group Δ] [MulDistribMulAction Δ H]

omit [Finite W] in
private theorem conj_unique (hk : ∀ x, q x = 1 → ∀ a, v x * t a = t a * v x)
    (hcen : ∀ c ∈ t.range, (∀ x, v x * c = c * v x) → c = 1)
    (hstab : ∀ (δ : Δ) c, c ∈ t.range → δ • c ∈ t.range)
    (s : W → M) (hs : ∀ w, q (s w) = w)
    (δ : Δ) {a b : H} (ha : a ∈ t.range) (hb : b ∈ t.range)
    (he : ∀ w, a * (δ • v (s w)) * a⁻¹ = b * (δ • v (s w)) * b⁻¹) : a = b := by
  let c := δ⁻¹ • (b⁻¹ * a)
  have hc : c ∈ t.range := hstab _ _ (t.range.mul_mem (t.range.inv_mem hb) ha)
  have hw (w : W) : v (s w) * c = c * v (s w) := by
    apply MulAction.injective δ
    dsimp only [c]
    rw [smul_mul' δ, smul_mul' δ, smul_inv_smul]
    calc
      _ = b⁻¹ * (b * (δ • v (s w)) * b⁻¹) * a := by group
      _ = _ := by rw [← he]; group
  have hfix : c = 1 := by
    apply hcen c hc
    intro x
    obtain ⟨d, hd⟩ := hc
    have hx := hk (x * (s (q x))⁻¹) (by rw [map_mul, map_inv, hs, mul_inv_cancel]) d
    rw [hd] at hx
    calc
      v x * c = v (x * (s (q x))⁻¹) * (v (s (q x)) * c) := by rw [map_mul, map_inv]; group
      _ = c * v x := by rw [hw, ← mul_assoc, hx, map_mul, map_inv]; group
  have := congrArg (δ • ·) hfix
  dsimp only [c] at this
  rw [smul_inv_smul, smul_one, inv_mul_eq_one] at this
  exact this.symm

/-- The corrections for a family of homomorphisms with a composition law on
values form a locally constant left cocycle. -/
theorem twist [TopologicalSpace Δ] (U : Δ → M →* H)
    (hq : Function.Surjective q) (ht : Function.Injective t)
    (hp : Function.Bijective (fun a : A => a ^ Nat.card W))
    (hn : ∀ x a, v x * t a * (v x)⁻¹ ∈ t.range)
    (hk : ∀ x, q x = 1 → ∀ a, v x * t a = t a * v x)
    (hgen : ∀ N : A →* A, (∀ x a b, t b = v x * t a * (v x)⁻¹ → N b = N a) →
      ∀ a, N a = 1)
    (hstab : ∀ (δ : Δ) c, c ∈ t.range → δ • c ∈ t.range)
    (hagree : ∀ δ x, q x = 1 → U δ x = δ • v x)
    (hd : ∀ δ x, U δ x * (δ • v x)⁻¹ ∈ t.range)
    (hmul : ∀ δ ρ x, ∃ y, v y = U ρ x ∧ U δ y = U (δ * ρ) x)
    (hU : ∀ x, IsLocallyConstant (fun δ => U δ x))
    (hv : ∀ x, IsLocallyConstant (fun δ : Δ => δ • v x)) :
    ∃ b : Δ → H, (∀ δ ρ, b (δ * ρ) = b δ * δ • b ρ) ∧ IsLocallyConstant b ∧
      (∀ δ, b δ ∈ t.range) ∧ (∀ δ, (∀ x, U δ x = δ • v x) → b δ = 1) ∧
      ∀ δ x, U δ x = b δ * (δ • v x) * (b δ)⁻¹ := by
  have exists_b (δ : Δ) : ∃ b ∈ t.range, ∀ x, U δ x = b * (δ • v x) * b⁻¹ := by
    let V : M →* H := ⟨⟨fun x => δ • v x, by rw [map_one, smul_one]⟩,
      fun x y => by simp only [map_mul, smul_mul']⟩
    refine average q t (U δ) V hq ht hp ?_ (hagree δ) (hd δ)
    intro x a
    obtain ⟨a', ha'⟩ := hstab δ⁻¹ _ (show t a ∈ t.range from ⟨a, rfl⟩)
    have := hstab δ _ (hn x a')
    rw [smul_mul', smul_mul', ha', smul_inv_smul, smul_inv'] at this
    exact this
  choose b hb he using exists_b
  choose s hs using fun w => hq w
  have hcen (c) (hc : c ∈ t.range) (hh : ∀ x, v x * c = c * v x) :=
    centralizer q t v hq ht hp.injective hn hk hgen hc hh
  have hu (δ : Δ) {c d : H} (hc : c ∈ t.range) (hd : d ∈ t.range) :=
    conj_unique q t v hk hcen hstab s hs δ hc hd
  refine ⟨b, ?_, ?_, hb, ?_, he⟩
  · intro δ ρ
    apply hu (δ * ρ) (hb _) (t.range.mul_mem (hb δ) (hstab δ _ (hb ρ)))
    intro w
    obtain ⟨y, hy, hy'⟩ := hmul δ ρ (s w)
    rw [← he, ← hy', he δ, hy, he ρ, smul_mul', smul_mul', smul_inv', mul_smul]
    group
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro δ
    have hu' := Filter.eventually_all.mpr (fun w => (hU (s w)).eventually_eq δ)
    have hv' := Filter.eventually_all.mpr (fun w => (hv (s w)).eventually_eq δ)
    exact (hu'.and hv').mono fun ρ ⟨huρ, hvρ⟩ => by
      apply hu δ (hb ρ) (hb δ)
      intro w
      change ∀ w, U ρ (s w) = U δ (s w) at huρ
      change ∀ w, ρ • v (s w) = δ • v (s w) at hvρ
      rw [← he δ, ← huρ, he ρ, hvρ]
  · intro δ h
    apply hu δ (hb _) t.range.one_mem
    intro w
    rw [← he, h, one_mul, inv_one, mul_one]

end Langlands.Endoscopy.Weighted.Facet.CoverComparison
