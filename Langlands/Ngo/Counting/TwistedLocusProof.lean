import Langlands.Ngo.Counting.TwistedLocus
import Langlands.Group.TwistedCosetProof

/-! # From twisted geometric points to rational cosets -/

namespace Langlands.Ngo.Counting

open MulAction TwistedCoset

universe u v w t

variable {G : Type u} [Group G] {σ : G ≃* G} {X : Type v} [MulAction G X] {x : X}
  {P : Type w} [CommGroup P] {s : P ≃* P} {φ : stabilizer G x →* P}

private theorem lift_fixed (hsurj : Function.Surjective φ)
    (hσ : ∀ a, ∃ d, d.val = σ a.val ∧ φ d = s (φ a))
    (hL : ∀ a ∈ φ.ker, ∃ d ∈ φ.ker, a.val * σ d.val = d.val) (h : P) :
    (∃ a : stabilizer (rational σ) x, φ (includeStabilizer σ x a) = h) ↔ s h = h := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨d, hd, he⟩ := hσ (includeStabilizer σ x a)
    have ha : σ a.val.val = a.val.val := a.val.property
    rw [← he, show d = includeStabilizer σ x a from Subtype.ext (hd.trans ha)]
  · intro hh
    obtain ⟨a, ha⟩ := hsurj h
    obtain ⟨d, hd, he⟩ := hσ a
    have hk : a⁻¹ * d ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, ha, hh, inv_mul_cancel]
    obtain ⟨z, hz, hfix⟩ := hL _ hk
    change a.val⁻¹ * d.val * σ z.val = z.val at hfix
    have hf : σ (a.val * z.val) = a.val * z.val := by
      rw [map_mul, ← hd, ← inv_mul_eq_iff_eq_mul, ← mul_assoc, hfix]
    let b : stabilizer (rational σ) x := ⟨⟨a.val * z.val, hf⟩, (a * z).property⟩
    refine ⟨b, ?_⟩
    change φ (a * z) = h
    rw [map_mul, MonoidHom.mem_ker.mp hz, mul_one, ha]

private theorem twist_smul {K : Subgroup G} (hK : ∀ k ∈ K, σ k ∈ K)
    (j : G) (q : G ⧸ K) : j • twist σ K hK 1 q = twist σ K hK j q := by
  induction q using QuotientGroup.induction_on with
  | _ a =>
    change QuotientGroup.mk (j * (1 * σ a)) = QuotientGroup.mk (j * σ a)
    rw [one_mul]

private theorem restrict_twist {K : Subgroup G} {U : Set X} {M : Type t} [MulAction P M]
    {p : P} {τ : M ≃ M} (D : M ≃ ↥(locus K x U)) (f : G ⧸ K → G ⧸ K)
    (hf : ∀ m, (D (p • τ m)).val = f (D m).val) :
    ∃ E : FixedTwist p τ ≃ ↥(locus K x U ∩ {y | f y = y}),
      ∀ m, (E m).val = (D m.val).val := by
  let E : FixedTwist p τ → ↥(locus K x U ∩ {y | f y = y}) := fun m =>
    ⟨(D m.val).val, (D m.val).property, (hf m.val).symm.trans
      (congrArg (fun n => (D n).val) m.property)⟩
  have hb : Function.Bijective E := by
    constructor
    · intro m n h
      have he := congrArg Subtype.val h
      exact Subtype.ext (D.injective (Subtype.ext he))
    · intro y
      obtain ⟨m, hm⟩ := D.surjective ⟨y.val, y.property.1⟩
      have he : (D m).val = y.val := congrArg Subtype.val hm
      have hfix : p • τ m = m := by
        apply D.injective
        apply Subtype.ext
        rw [hf, he]
        exact y.property.2
      exact ⟨⟨m, hfix⟩, Subtype.ext he⟩
  exact ⟨Equiv.ofBijective E hb, fun _ => rfl⟩

/-- Identify the points of a fixed twist and the labels of arrows between them. -/
theorem twistedLocus : TwistedLocusStatement.{u,v,w,t} := by
  intro G _ σ K hK hL X _ x U hU P _ s φ hsurj hσ hker M _ τ D hD hact j hj b hb
  let H := stabilizer (rational σ) x
  let J := stabilizer (rational σ) (b⁻¹ • x)
  obtain ⟨ht, hall⟩ := (descent G σ K hK hL j.val).2 b hb
  obtain ⟨hl, hstab⟩ := hall X x U hU
  obtain ⟨e, he, heq⟩ := hstab j.property hj
  let ρ : J →* P := (φ.comp (includeStabilizer σ x)).comp e.symm.toMonoidHom
  have hρ (a : H) : ρ (e a) = φ (includeStabilizer σ x a) := by
    change φ (includeStabilizer σ x (e.symm (e a))) = _
    rw [e.symm_apply_apply]
  have hf (m : M) : (D (φ j • τ m)).val = twist σ K hK j.val (D m).val := by
    rw [hact, hD, twist_smul]
  obtain ⟨E, hE⟩ := restrict_twist D _ hf
  let L := Set.BijOn.equiv _ hl
  let q := E.trans L.symm
  have hq (m : FixedTwist (φ j) τ) : translateRational σ K b (q m).val = (D m.val).val := by
    exact (congrArg Subtype.val (L.apply_symm_apply (E m))).trans (hE m)
  refine ⟨e, ρ, q, he, hρ, ?_, hq, ?_⟩
  · intro h
    have hequiv : h * φ j * (s h)⁻¹ = φ j ↔ s h = h := by
      rw [mul_inv_eq_iff_eq_mul, mul_comm h (φ j), mul_right_inj, eq_comm]
    rw [hequiv, ← lift_fixed hsurj hσ hker h]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e.symm a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨e a, hρ a⟩
  · intro a m n
    obtain ⟨t, rfl⟩ := e.surjective a
    have hinj : Function.Injective (translateRational σ K b) := fun _ _ h =>
      ht.injOn (Set.mem_univ _) (Set.mem_univ _) h
    rw [hρ, ← hinj.eq_iff, heq, hq, hq]
    have hi : Function.Injective (fun y : M => (D y).val) := Subtype.val_injective.comp D.injective
    rw [← hi.eq_iff, hact]
    rfl

end Langlands.Ngo.Counting
