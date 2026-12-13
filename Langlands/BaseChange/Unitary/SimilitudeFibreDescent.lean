import Langlands.BaseChange.Unitary.SimilitudeFiniteCocycles

/-! # Finiteness of rational classes by descent of geometric conjugators -/

noncomputable section

set_option autoImplicit false

open Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

variable {X Y Δ Γ A : Type} [Group X] [Group Y] [Group Δ] [Group Γ] [Fintype Γ] [CommGroup A]

/-- Two conjugators with the same target differ on the left by a centralizer element. -/
theorem div_mem_twistedCentralizer_of_eq {θ : Y →* Y} {g x y : Y}
    (h : twistedConj θ x g = twistedConj θ y g) : x / y ∈ twistedCentralizer θ g := by
  change twistedConj θ (x / y) g = g
  rw [div_eq_mul_inv, ← twistedConj_mul, h, twistedConj_mul, mul_inv_cancel, twistedConj_one]

private theorem twistedConj_map {θ : Y →* Y} (r : Y →* Y)
    (hr : ∀ a, r (θ a) = θ (r a)) (x g : Y) :
    twistedConj θ (r x) (r g) = r (twistedConj θ x g) := by
  simp only [twistedConj, map_mul, map_inv, hr]

omit [Fintype Γ] in
/-- A fixed point for the kernel of a quotient has an orbit map on the quotient. -/
private theorem action_eq_of_fixed (π : Δ →* Γ) (r : Δ → Y →* Y)
    (hr : ∀ s t y, r (s * t) y = r s (r t y)) {y : Y}
    (hy : ∀ s, π s = 1 → r s y = y) {s t : Δ} (hst : π s = π t) : r s y = r t y := by
  have h := hy (t⁻¹ * s) (by rw [map_mul, map_inv, hst, inv_mul_cancel])
  have ht := congrArg (r t) h
  rwa [← hr, mul_inv_cancel_left] at ht

set_option maxHeartbeats 600000 in
/-- Suppose a geometric fibre has conjugators defined over a single finite
Galois extension. If its centralizer there has finite power classes and torsion,
then the fibre has finitely many rational twisted conjugacy classes. -/
theorem nonempty_similitudeFibreRepresentatives_of_descent
    {θ : X →* X} {η : Y →* Y} {p : X → Prop} (j : X →* Y) (hj : Function.Injective j)
    (hjθ : ∀ x, j (θ x) = η (j x)) (π : Δ →* Γ) (hπ : Function.Surjective π)
    (r : Δ → Y →* Y) (hr : ∀ s t y, r (s * t) y = r s (r t y))
    (hrη : ∀ s y, r s (η y) = η (r s y))
    (hfix : ∀ y, y ∈ Set.range j ↔ ∀ s, r s y = y)
    (b : X) (i : A →* Y) (hi : Function.Injective i)
    (hiC : ∀ y, y ∈ Set.range i ↔ y ∈ twistedCentralizer η (j b) ∧ ∀ s, π s = 1 → r s y = y)
    (hA : PowerClassFinite (Fintype.card Γ) A)
    (hc : ∀ x : Subtype p, ∃ c : Y, twistedConj η c (j b) = j x.val ∧
      ∀ s, π s = 1 → r s c = c) : Nonempty (SimilitudeFibreRepresentatives θ p) := by
  classical
  choose c hcx hcf using hc
  choose S hS using hπ
  have hjr (s : Δ) (x : X) : r s (j x) = j x := (hfix _).mp ⟨x, rfl⟩ s
  have hik (a : A) := (hiC _).mp (show i a ∈ Set.range i from ⟨a, rfl⟩)
  have orbit (s : Δ) {y : Y} (hy : ∀ t, π t = 1 → r t y = y) (t : Δ) (ht : π t = 1) :
      r t (r s y) = r s y := by
    rw [← hr]
    exact action_eq_of_fixed π r hr hy (by rw [map_mul, ht, one_mul])
  have act (s : Γ) (a : A) : ∃ a' : A, i a' = r (S s) (i a) := by
    apply (hiC _).mpr
    refine ⟨?_, orbit _ (hik a).2⟩
    change twistedConj η (r (S s) (i a)) (j b) = j b
    have h : twistedConj η (i a) (j b) = j b := (hik a).1
    have h' := twistedConj_map _ (hrη (S s)) (i a) (j b)
    rwa [h, hjr] at h'
  choose R hR using act
  let ρ (s : Γ) : A →* A :=
    { toFun := R s
      map_one' := hi (by rw [hR, map_one, map_one])
      map_mul' := fun a a' => hi (by rw [hR, map_mul, map_mul, map_mul, hR, hR]) }
  have diff (x : Subtype p) (s : Γ) : ∃ a, i a = r (S s) (c x) / c x := by
    apply (hiC _).mpr
    constructor
    · apply div_mem_twistedCentralizer_of_eq
      have h := twistedConj_map _ (hrη (S s)) (c x) (j b)
      rwa [hcx, hjr, hjr, ← hcx] at h
    · intro t ht
      rw [map_div, orbit _ (hcf x) t ht, hcf x t ht]
  choose z hz using diff
  have hz' (x : Subtype p) (s : Δ) : i (z x (π s)) = r s (c x) / c x := by
    rw [hz, action_eq_of_fixed π r hr (hcf x) (hS (π s))]
  have cocycle (x : Subtype p) (s t : Γ) : z x (s * t) = ρ s (z x t) * z x s := by
    apply hi
    have hst : π (S s * S t) = s * t := by rw [map_mul, hS, hS]
    have he := hz' x (S s * S t)
    rw [hst, hr] at he
    rw [he, map_mul, show i (ρ s (z x t)) = _ from hR s (z x t), hz, hz, map_div,
      div_mul_div_cancel]
  refine nonempty_similitudeFibreRepresentatives_of_cocycles ρ z cocycle hA ?_
  rintro x y ⟨a, ha⟩
  have hd (s : Δ) : r s (i a * c x) / (i a * c x) = r s (c y) / c y := by
    have hρ : i (ρ (π s) a) = r s (i a) :=
      (hR (π s) a).trans (action_eq_of_fixed π r hr (hik a).2 (hS (π s)))
    rw [← hz', ha, ← mul_div_assoc, mul_comm (z x (π s)), map_mul (r s),
      map_div i, map_mul i, hρ, hz']
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  have hd' : (i a * c x)⁻¹ * c y ∈ Set.range j := by
    apply (hfix _).mpr
    intro s
    have h := (div_eq_iff_eq_mul).mp (hd s)
    rw [map_mul, map_inv, h, div_eq_mul_inv]
    group
  obtain ⟨u, hu⟩ := hd'
  refine ⟨u, Subgroup.mem_top _, hj ?_⟩
  rw [map_mul, map_mul, map_inv, hjθ]
  change twistedConj η (j u) (j x.val) = j y.val
  have hx : twistedConj η (i a * c x) (j b) = j x.val := by
    rw [← twistedConj_mul, show twistedConj η (i a) (j b) = j b from (hik a).1, hcx]
  rw [← hx, twistedConj_mul, hu, mul_inv_cancel_left, hcx]

end Langlands.BaseChange.Unitary
