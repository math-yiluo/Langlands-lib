import Langlands.Ngo.Counting.RationalTwistTransport

/-! # Lifting twist changes and descending conjugation -/

namespace Langlands.Ngo.Counting

open GroupTheory Function

universe u v w r l

variable {A : Type u} [CommGroup A] {T : Type v} [CommGroup T]
  {H : Type w} [Group H] {G : Type r} [Group G] {P : Type l} [CommGroup P]

private theorem lift_change (σ : T ≃* T) (κ : T →* P) (s : P ≃* P)
    (hκ : Surjective κ) (hs : ∀ x, s (κ x) = κ (σ x))
    (hl : ∀ k, κ k = 1 → ∃ c, k * σ c = c) (z z' : T) :
    GroupTheory.twistClass s (κ z) = GroupTheory.twistClass s (κ z') ↔
      ∃ y, y * z * (σ y)⁻¹ = z' := by
  change (QuotientGroup.mk (κ z) : P ⧸ (twistChange s).range) = QuotientGroup.mk (κ z') ↔ _
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨y, rfl⟩ := hκ p
    change κ y * (s (κ y))⁻¹ = (κ z)⁻¹ * κ z' at hp
    let k := (z⁻¹ * z') * (y * (σ y)⁻¹)⁻¹
    have hk : κ k = 1 := by
      unfold k
      rw [map_mul, map_mul, map_inv, map_inv, map_mul, map_inv, ← hs, hp, mul_inv_cancel]
    obtain ⟨c, hc⟩ := hl k hk
    refine ⟨c * y, ?_⟩
    rw [map_mul, mul_inv_rev]
    calc
      _ = c * (σ c)⁻¹ * (y * (σ y)⁻¹) * z := by ac_rfl
      _ = z' := by
        rw [← eq_mul_inv_iff_mul_eq.mpr hc]
        unfold k
        rw [inv_mul_cancel_right, mul_comm _ z, mul_inv_cancel_left]
  · rintro ⟨y, rfl⟩
    refine ⟨κ y, ?_⟩
    change κ y * (s (κ y))⁻¹ = _
    rw [map_mul, map_mul, map_inv, hs, mul_comm (κ y) (κ z), mul_assoc, inv_mul_cancel_left]

private theorem fixed_difference {ρ : G ≃* G} {j x y : G}
    (hx : j * ρ x = x) (hy : j * ρ y = y) : ρ (x⁻¹ * y) = x⁻¹ * y := by
  rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq.mpr hx, eq_inv_mul_iff_mul_eq.mpr hy]
  group

private theorem descend_action (f : A →* T) (i : H →* G) (t : T →* G)
    (hi : Injective i) (b : G) (h : ∀ a, ∃ x, i x = b⁻¹ * (t (f a) * b)) :
    ∃! d, DescendsConjugation f i t b d := by
  choose d hd using h
  let D : A →* H :=
    { toFun := d
      map_one' := hi (by rw [hd, map_one, map_one, map_one, one_mul, inv_mul_cancel])
      map_mul' := fun a c => hi (by rw [hd, map_mul i, hd, hd, map_mul, map_mul]; group) }
  refine ⟨D, fun a => (mul_eq_of_eq_inv_mul (hd a)).symm, ?_⟩
  intro d' hd'
  ext a
  exact hi ((eq_inv_mul_iff_mul_eq.mpr (hd' a).symm).trans (hd a).symm)

/-- Frobenius descent of the translated homomorphism, with its rational
conjugacy formula for any two lifts of one class. -/
theorem rationalTwistTransport : RationalTwistTransportStatement.{u,v,w,r,l} := by
  intro A _ T _ f M σ V hf H _ G _ i K ρ U hi t ht P _ κ s hκ hk hs z b hb
  have comm (x y : T) : t x * t y = t y * t x := by rw [← map_mul, ← map_mul, mul_comm]
  constructor
  · apply descend_action f i t hi.1 b
    intro a
    apply (hi.2.1 _).mp
    apply fixed_difference hb
    rw [map_mul, ht, (hf.2.1 _).mpr ⟨a, rfl⟩, ← mul_assoc, comm, mul_assoc, hb]
  intro d hd
  constructor
  · intro hinj a a' he
    apply hf.1
    apply hinj
    apply mul_right_cancel (b := b)
    rw [hd, hd, he]
  intro z' b' d' hb' hd'
  have hl (k) (h : κ k = 1) : ∃ c, k * σ c = c := by
    have hv : k ∈ V := by rw [← hk, MonoidHom.mem_ker]; exact h
    obtain ⟨c, _, hc⟩ := hf.2.2.2.2 k hv
    exact ⟨c, hc⟩
  rw [lift_change σ κ s hκ hs hl]
  constructor
  · rintro ⟨y, hy⟩
    have he : t z' * ρ (t y * b) = t y * b := by
      rw [← hy, map_mul, map_inv, map_mul, map_mul, ht, mul_assoc (t y * t z),
        inv_mul_cancel_left, mul_assoc, hb]
    obtain ⟨h, hh⟩ := (hi.2.1 _).mp (fixed_difference hb' he)
    have hyb : t y * b = b' * i h := (mul_eq_of_eq_inv_mul hh).symm
    refine ⟨y, h, hy, hyb, ?_⟩
    intro a
    apply hi.1
    rw [map_mul, map_inv, map_mul, eq_mul_inv_iff_mul_eq]
    apply mul_left_cancel (a := b')
    rw [← mul_assoc, ← hd', mul_assoc, ← hyb, ← mul_assoc, comm, mul_assoc, hd,
      ← mul_assoc, hyb, mul_assoc]
  · rintro ⟨y, _, hy, _, _⟩
    exact ⟨y, hy⟩

end Langlands.Ngo.Counting
