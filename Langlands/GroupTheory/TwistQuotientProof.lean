import Langlands.GroupTheory.TwistQuotient

namespace Langlands.GroupTheory

universe u v w

/-- Correct lifts by twisted coboundaries and then restrict the quotient to torsion. -/
theorem twistQuotient : TwistQuotientStatement.{u, v, w} := by
  intro P _ Q _ π hπ _ s t he
  have hc (p : P) : π (twistChange s p) = twistChange t (π p) := by
    change π (p * (s p)⁻¹) = π p * (t (π p))⁻¹
    rw [map_mul, map_inv, he]
  let r : TwistCoinvariants s →* TwistCoinvariants t := QuotientGroup.map _ _ π (by
    rintro _ ⟨p, rfl⟩
    exact ⟨π p, (hc p).symm⟩)
  have hr (p : P) : r (twistClass s p) = twistClass t (π p) := rfl
  -- First compute the kernel on all coinvariants.
  have hk (a : TwistCoinvariants s) : r a = 1 ↔ ∃ k : π.ker, a = twistClass s k.val := by
    constructor
    · obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (twistChange s).range a
      change r (twistClass s p) = 1 → _
      rw [hr]
      intro hp
      obtain ⟨q, hq⟩ := (QuotientGroup.eq_one_iff (N := (twistChange t).range) (π p)).mp hp
      obtain ⟨d, rfl⟩ := hπ q
      refine ⟨⟨p * (twistChange s d)⁻¹, ?_⟩, ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_inv, hc, hq, mul_inv_cancel]
      · have hd : twistClass s (twistChange s d) = 1 :=
          (QuotientGroup.eq_one_iff (N := (twistChange s).range) _).mpr ⟨d, rfl⟩
        change twistClass s p = twistClass s (p * (twistChange s d)⁻¹)
        rw [map_mul, map_inv, hd, inv_one, mul_one]
    · rintro ⟨k, rfl⟩
      rw [hr, MonoidHom.mem_ker.mp k.property, map_one]
  let ρ := (r.comp (CommGroup.torsion _).subtype).codRestrict (CommGroup.torsion _) fun a =>
    r.isOfFinOrder a.property
  have hsur : Function.Surjective ρ := by
    intro b
    obtain ⟨q, hq⟩ := QuotientGroup.mk'_surjective (twistChange t).range b.val
    obtain ⟨p, rfl⟩ := hπ q
    have hp : r (twistClass s p) = b.val := hq
    refine ⟨⟨twistClass s p, ?_⟩, Subtype.ext hp⟩
    -- A positive power of the lift is represented by an element of the finite kernel.
    obtain ⟨n, hn, hb⟩ :=
      isOfFinOrder_iff_pow_eq_one.mp (show IsOfFinOrder b.val from b.property)
    obtain ⟨k, hk'⟩ := (hk ((twistClass s p) ^ n)).mp (by rw [map_pow, hp, hb])
    apply IsOfFinOrder.of_pow (n := n) _ hn.ne'
    rw [hk']
    exact ((twistClass s).comp π.ker.subtype).isOfFinOrder (isOfFinOrder_of_finite k)
  have hker (a : CommGroup.torsion (TwistCoinvariants s)) : ρ a = 1 ↔
      ∃ k : π.ker, a.val = twistClass s k.val := by
    rw [← hk]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  refine ⟨ρ, hsur, fun a p ha => (congrArg r ha).trans (hr p), hker, ?_⟩
  intro D _ κ
  constructor
  · rintro ⟨χ, rfl⟩ k a ha
    rw [MonoidHom.comp_apply, (hker a).mpr ⟨k, ha⟩, map_one]
  · intro h
    have hle : ρ.ker ≤ κ.ker := by
      intro a ha
      obtain ⟨k, hk'⟩ := (hker a).mp ha
      exact h k a hk'
    choose u hu using hsur
    exact ⟨_, ρ.liftOfRightInverse_comp u hu ⟨κ, hle⟩⟩

end Langlands.GroupTheory
