import Langlands.Ngo.Counting.RationalTwistedCosets
import Langlands.Group.TwistedCosetProof

/-! # Descent of a twisted fixed locus in an ambient coset space -/

namespace Langlands.Ngo.Counting

open Function

universe u v w r

private theorem fixed_ratio {G : Type*} [Group G] {ρ : G ≃* G} {b j g : G}
    (hb : j * ρ b = b) (hg : j * ρ g = g) : ρ (b⁻¹ * g) = b⁻¹ * g := by
  rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq.mpr hb, eq_inv_mul_iff_mul_eq.mpr hg,
    mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- Adjust representatives by Lang's equation, descend their ratios, and
compare translations before and after the choice of a trivialization. -/
theorem rationalTwistedCosets : RationalTwistedCosetsStatement.{u,v,w,r} := by
  intro H _ G _ i K ρ U hmodel P _ X _ δ D R hi him hδ p j hp
  obtain ⟨hinj, hρ, hint, hU, hlang⟩ := hmodel
  have hstable (g) (hg : g ∈ U) := (hU g).mpr hg
  have hlift (m : FixedTwist p δ) : ∃ g, D m.val = QuotientGroup.mk g ∧ j * ρ g = g := by
    have htw : TwistedCoset.twist ρ U hstable j (D m.val) = D m.val := by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (D m.val)
      calc
        _ = j • D (δ m.val) := by rw [hδ _ _ hg.symm, ← hg]; rfl
        _ = _ := by rw [← hp, m.property]
    obtain ⟨g, hg, he⟩ := ((TwistedCoset.descent.{v,0} G ρ U hstable hlang j).1 _).mp htw
    exact ⟨g, hg.symm, he⟩
  constructor
  · intro m
    obtain ⟨g, hg, he⟩ := hlift m
    refine ⟨g, hg, he, ?_⟩
    intro g' hg' he'
    obtain ⟨k, hk⟩ := (hρ _).mp (fixed_ratio he he')
    have hkK : k ∈ K := (hint k).mp (hk.symm ▸ QuotientGroup.eq.mp (hg.symm.trans hg'))
    refine ⟨⟨k, hkK⟩, mul_eq_of_eq_inv_mul hk, ?_⟩
    intro a ha
    exact Subtype.ext (hinj ((eq_inv_mul_iff_mul_eq.mpr ha).trans hk.symm))
  intro b hb
  have eqv (h h' : H) : (QuotientGroup.mk h : H ⧸ K) = QuotientGroup.mk h' ↔
      (QuotientGroup.mk (b * i h) : G ⧸ U) = QuotientGroup.mk (b * i h') := by
    rw [QuotientGroup.mk_mul_left_cancel_iff, QuotientGroup.eq, QuotientGroup.eq,
      ← map_inv, ← map_mul, hint]
  have hrep (m : FixedTwist p δ) : ∃ h : H, D m.val = QuotientGroup.mk (b * i h) := by
    obtain ⟨g, hg, he⟩ := hlift m
    obtain ⟨h, hh⟩ := (hρ _).mp (fixed_ratio hb he)
    exact ⟨h, by rw [hh, mul_inv_cancel_left, hg]⟩
  choose f hf using hrep
  let e : FixedTwist p δ → ↥(translatedLocus i K b R) := fun m =>
    ⟨QuotientGroup.mk (f m), f m, rfl, (him _).mp ⟨m.val, hf m⟩⟩
  have he (m : FixedTwist p δ) (h : H) : (e m).val = QuotientGroup.mk h ↔
      D m.val = QuotientGroup.mk (b * i h) := by
    rw [hf]
    exact eqv _ _
  have hbij : Bijective e := by
    constructor
    · intro m n h
      exact Subtype.ext (hi (((he m (f n)).mp (congrArg Subtype.val h)).trans (hf n).symm))
    · rintro ⟨q, h, rfl, hr⟩
      obtain ⟨m, hm⟩ := (him _).mpr hr
      have hfix : p • δ m = m := by
        apply hi
        rw [hp, hδ _ _ hm, hm]
        change QuotientGroup.mk (j * ρ (b * i h)) = _
        rw [map_mul, ← mul_assoc, hb, (hρ _).mpr ⟨h, rfl⟩]
      exact ⟨⟨m, hfix⟩, Subtype.ext ((he _ h).mpr hm)⟩
  refine ⟨Equiv.ofBijective e hbij, he, ?_, ?_⟩
  · intro h
    constructor
    · rintro ⟨a, ha, hr⟩
      obtain ⟨m, hm⟩ := (him _).mpr hr
      exact (him _).mp ⟨m, hm.trans ((eqv a h).mp ha)⟩
    · exact fun hr => ⟨h, rfl, hr⟩
  intro a d t ht ha m n
  change a • m.val = n.val ↔ QuotientGroup.mk (d * f m) = (e n).val
  rw [eq_comm (a := QuotientGroup.mk _), he, ← hi.eq_iff, ha, hf m]
  change QuotientGroup.mk (t * (b * i (f m))) = D n.val ↔ _
  rw [← mul_assoc, ht, mul_assoc, ← map_mul, eq_comm]

end Langlands.Ngo.Counting
