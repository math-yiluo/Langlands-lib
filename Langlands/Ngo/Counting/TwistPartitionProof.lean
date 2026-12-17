import Langlands.Ngo.Counting.TwistPartition
import Langlands.Group.TwistedCosetProof

/-! # The ambient coboundary and partition at Frobenius -/

namespace Langlands.Ngo.Counting

open MulAction TwistedCoset

universe u v w t r

variable {G : Type u} [Group G] {σ : G ≃* G} {X : Type v} [MulAction G X] {x : X}
  {P : Type w} [CommGroup P] {s : P ≃* P} {φ : stabilizer G x →* P}

private theorem lift_twisted_conjugacy
    (hc : ∀ a d : stabilizer G x, Commute a d) (hsurj : Function.Surjective φ)
    (hσ : ∀ a, ∃ d, d.val = σ a.val ∧ φ d = s (φ a))
    (hL : ∀ a ∈ φ.ker, ∃ d ∈ φ.ker, a.val * σ d.val = d.val)
    (j k : stabilizer G x) :
    (∃ h, h * φ j * (s h)⁻¹ = φ k) ↔
      ∃ a : stabilizer G x, a.val * j.val * (σ a.val)⁻¹ = k.val := by
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨a, rfl⟩ := hsurj h
    obtain ⟨d, hd, he⟩ := hσ a
    let l := a * j * d⁻¹
    have hl : φ l = φ k := by
      unfold l
      rw [map_mul, map_mul, map_inv, he, hh]
    have hk : l⁻¹ * k ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hl, inv_mul_cancel]
    obtain ⟨z, _, hz⟩ := hL _ hk
    change l.val⁻¹ * k.val * σ z.val = z.val at hz
    have hcomm : z.val * l.val = l.val * z.val := congrArg Subtype.val (hc z l).eq
    refine ⟨z * a, ?_⟩
    change z.val * a.val * j.val * (σ (z.val * a.val))⁻¹ = k.val
    rw [map_mul, ← hd, mul_inv_rev]
    calc
      _ = z.val * l.val * (σ z.val)⁻¹ := by
        change _ = z.val * (a.val * j.val * d.val⁻¹) * (σ z.val)⁻¹
        simp only [mul_assoc]
      _ = k.val := by
        rw [hcomm, mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_iff_eq_mul, ← mul_assoc, hz]
  · rintro ⟨a, ha⟩
    obtain ⟨d, hd, he⟩ := hσ a
    have hl : a * j * d⁻¹ = k := Subtype.ext (by
      change a.val * j.val * d.val⁻¹ = k.val
      rw [hd, ha])
    exact ⟨φ a, by rw [← he, ← map_inv, ← map_mul, ← map_mul, hl]⟩

private theorem transporter_orbit {a b : G} {j k : stabilizer G x}
    (ha : a⁻¹ * σ a = j.val) (hb : b⁻¹ * σ b = k.val) :
    (∃ d : stabilizer G x, d.val * j.val * (σ d.val)⁻¹ = k.val) ↔
      ∃ r : rational σ, r.val • (a • x) = b • x := by
  rw [← ha, ← hb]
  constructor
  · rintro ⟨d, hd⟩
    have hr : σ (b * d.val * a⁻¹) = b * d.val * a⁻¹ := by
      have hb' : σ b = b * (d.val * (a⁻¹ * σ a) * (σ d.val)⁻¹) :=
        (inv_mul_eq_iff_eq_mul.mp hd.symm)
      rw [map_mul, map_mul, map_inv, hb']
      group
    refine ⟨⟨_, hr⟩, ?_⟩
    change (b * d.val * a⁻¹) • (a • x) = b • x
    rw [mul_smul, inv_smul_smul, mul_smul, show d.val • x = x from d.property]
  · rintro ⟨r, hr⟩
    have hd : b⁻¹ * r.val * a ∈ stabilizer G x := by
      change (b⁻¹ * r.val * a) • x = x
      rw [mul_smul, mul_smul, hr, inv_smul_smul]
    refine ⟨⟨_, hd⟩, ?_⟩
    change b⁻¹ * r.val * a * (a⁻¹ * σ a) * (σ (b⁻¹ * r.val * a))⁻¹ = b⁻¹ * σ b
    rw [map_mul, map_mul, map_inv, show σ r.val = r.val from r.property]
    group

/-- Lift each twist to a coboundary and identify its unique rational orbit index. -/
theorem twistPartition : TwistPartitionStatement.{u,v,w,t,r} := by
  intro G _ σ K hK hL X _ x hc P _ s φ hsurj hσ hker M _ τ he D hD hact z
  have htriv (j : stabilizer G x) (hj : φ j = z.back.twist) :
      ∃ g : G, g⁻¹ * σ g = j.val := by
    have htw (q : G ⧸ K) : twist σ K hK j.val q = j.val • twist σ K hK 1 q := by
      induction q using QuotientGroup.induction_on with
      | _ a =>
        change QuotientGroup.mk (j.val * σ a) = QuotientGroup.mk (j.val * (1 * σ a))
        rw [one_mul]
    have hfix : twist σ K hK j.val (D z.back.point) = D z.back.point := by
      rw [htw, ← hD, ← hact, hj, z.back.fixed]
    obtain ⟨b, _, hb⟩ := ((descent.{u,v} G σ K hK hL j.val).1 _).mp hfix
    exact ⟨b⁻¹, by rw [inv_inv, map_inv, mul_inv_eq_iff_eq_mul, hb]⟩
  refine ⟨htriv, ?_⟩
  intro C g j hg hrep
  obtain ⟨k, hk⟩ := hsurj z.back.twist
  obtain ⟨a, ha⟩ := htriv k hk
  have hiff (c : C) : twistClass s τ he (φ (j c)) z ↔
      ∃ b : rational σ, b.val • (a • x) = g c • x := by
    change (∃ h, h * z.back.twist * (s h)⁻¹ = φ (j c)) ↔ _
    rw [← hk, lift_twisted_conjugacy hc hsurj hσ hker, transporter_orbit ha (hg c)]
  obtain ⟨c, hc', hu⟩ := hrep a (ha.symm ▸ k.property)
  exact ⟨c, (hiff c).mpr hc', fun c' h => hu c' ((hiff c').mp h)⟩

end Langlands.Ngo.Counting
