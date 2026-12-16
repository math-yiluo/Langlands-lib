import Langlands.Group.TwistedCoset
import Mathlib.Tactic.Group

namespace Langlands.TwistedCoset

universe u v
variable {G : Type u} [Group G] {σ : G ≃* G} {K : Subgroup G} {j b : G}

private theorem fixed_iff (hK : ∀ k ∈ K, σ k ∈ K)
    (hL : ∀ k ∈ K, ∃ a ∈ K, k * σ a = a) (q : G ⧸ K) :
    twist σ K hK j q = q ↔ ∃ g : G, QuotientGroup.mk g = q ∧ j * σ g = g := by
  constructor
  · induction q using QuotientGroup.induction_on with
    | _ g =>
      intro h
      have hk : g⁻¹ * (j * σ g) ∈ K := QuotientGroup.eq.mp h.symm
      obtain ⟨a, ha, e⟩ := hL _ hk
      refine ⟨g * a, QuotientGroup.mk_mul_of_mem g ha, ?_⟩
      rw [map_mul, ← mul_assoc, ← inv_mul_eq_iff_eq_mul, ← mul_assoc]
      exact e
  · rintro ⟨g, rfl, hg⟩
    exact congrArg (fun z : G => (QuotientGroup.mk z : G ⧸ K)) hg

private theorem translate_bij (hK : ∀ k ∈ K, σ k ∈ K)
    (hL : ∀ k ∈ K, ∃ a ∈ K, k * σ a = a) (hb : j * σ b = b) :
    Set.BijOn (translateRational σ K b) Set.univ {q | twist σ K hK j q = q} := by
  refine ⟨?_, ?_, ?_⟩
  · intro q _
    induction q using QuotientGroup.induction_on with
    | _ a =>
      apply (fixed_iff hK hL _).2
      have ha : σ a.val = a.val := a.property
      exact ⟨b * a.val, rfl, by rw [map_mul, ← mul_assoc, hb, ha]⟩
  · intro q₁ _ q₂ _ h
    induction q₁ using QuotientGroup.induction_on with
    | _ a =>
      induction q₂ using QuotientGroup.induction_on with
      | _ c =>
        change (QuotientGroup.mk (b * a.val) : G ⧸ K) = QuotientGroup.mk (b * c.val) at h
        apply QuotientGroup.eq.mpr
        change a.val⁻¹ * c.val ∈ K
        exact QuotientGroup.eq.mp (QuotientGroup.mk_mul_left_cancel_iff.mp h)
  · intro q hq
    obtain ⟨g, rfl, hg⟩ := (fixed_iff hK hL q).1 hq
    have hf : σ (b⁻¹ * g) = b⁻¹ * g := by
      rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq.mpr hb, eq_inv_mul_iff_mul_eq.mpr hg]
      group
    let a : rational σ := ⟨b⁻¹ * g, hf⟩
    refine ⟨QuotientGroup.mk a, Set.mem_univ _, ?_⟩
    change (QuotientGroup.mk (b * (b⁻¹ * g)) : G ⧸ K) = QuotientGroup.mk g
    rw [mul_inv_cancel_left]

private theorem locus_iff {X : Type v} [MulAction G X] {x : X} {U : Set X}
    (hU : ∀ k ∈ K, ∀ y ∈ U, k • y ∈ U) (g : G) :
    QuotientGroup.mk g ∈ locus K x U ↔ g⁻¹ • x ∈ U := by
  constructor
  · rintro ⟨a, ha, h⟩
    have hm := hU _ (QuotientGroup.eq.mp ha.symm) _ h
    rwa [mul_smul, smul_inv_smul] at hm
  · exact fun h => ⟨g, rfl, h⟩

private theorem stabilizer_equiv (hb : j * σ b = b) {X : Type v} [MulAction G X]
    (x : X) (hc : ∀ z : MulAction.stabilizer G x, Commute j z.val) :
    ∃ e : MulAction.stabilizer (rational σ) x ≃* MulAction.stabilizer (rational σ) (b⁻¹ • x),
      ∀ t, (e t).val.val = b⁻¹ * t.val.val * b := by
  let T := MulAction.stabilizer (rational σ) x
  let T' := MulAction.stabilizer (rational σ) (b⁻¹ • x)
  have commute (t : G) (ht : t • x = x) : j * t * j⁻¹ = t := by
    rw [(hc ⟨t, ht⟩).eq, mul_inv_cancel_right]
  have hfix (t : T) : σ (b⁻¹ * t.val.val * b) = b⁻¹ * t.val.val * b := by
    have ht : σ t.val.val = t.val.val := t.val.property
    rw [map_mul, map_mul, map_inv, ht, eq_inv_mul_iff_mul_eq.mpr hb]
    calc
      _ = b⁻¹ * (j * t.val.val * j⁻¹) * b := by group
      _ = _ := by rw [commute _ t.property]
  let f : T →* T' := {
    toFun := fun t => ⟨⟨b⁻¹ * t.val.val * b, hfix t⟩, by
      change (b⁻¹ * t.val.val * b) • (b⁻¹ • x) = b⁻¹ • x
      have ht : t.val.val • x = x := t.property
      rw [mul_smul, smul_inv_smul, mul_smul, ht]⟩
    map_one' := by apply Subtype.ext; apply Subtype.ext; change b⁻¹ * 1 * b = 1; group
    map_mul' := by
      intro a c
      apply Subtype.ext
      apply Subtype.ext
      change b⁻¹ * (a.val.val * c.val.val) * b = (b⁻¹ * a.val.val * b) * (b⁻¹ * c.val.val * b)
      group }
  have hf : Function.Bijective f := by
    constructor
    · intro a c h
      apply Subtype.ext
      apply Subtype.ext
      have h' : b⁻¹ * a.val.val * b = b⁻¹ * c.val.val * b := congrArg (fun z : T' => z.val.val) h
      exact mul_left_cancel (mul_right_cancel h')
    · intro a
      let z := b * a.val.val * b⁻¹
      have hz : z • x = x := by
        have ha : a.val.val • (b⁻¹ • x) = b⁻¹ • x := a.property
        rw [show z = b * a.val.val * b⁻¹ from rfl, mul_smul, mul_smul, ha, smul_inv_smul]
      have hσz : σ z = z := by
        have ha : σ a.val.val = a.val.val := a.val.property
        apply mul_left_cancel (a := j)
        apply mul_right_cancel (b := j⁻¹)
        rw [commute _ hz]
        dsimp [z]
        rw [map_mul, map_mul, map_inv, ha, eq_inv_mul_iff_mul_eq.mpr hb]
        group
      refine ⟨⟨⟨z, hσz⟩, hz⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change b⁻¹ * (b * a.val.val * b⁻¹) * b = a.val.val
      group
  exact ⟨MulEquiv.ofBijective f hf, fun _ => rfl⟩

/-- Descent of twisted fixed cosets and their integral loci, with the equivariant
transport of rational stabilizers by conjugation. -/
theorem descent : DescentStatement.{u, v} := by
  intro G _ σ K hK hL j
  refine ⟨fixed_iff hK hL, ?_⟩
  intro b hb
  have bij := translate_bij hK hL hb
  refine ⟨bij, ?_⟩
  intro X _ x U hU
  have hmem (q : rational σ ⧸ integral σ K) :
      translateRational σ K b q ∈ locus K x U ↔ q ∈ locus (integral σ K) (b⁻¹ • x) U := by
    induction q using QuotientGroup.induction_on with
    | _ a =>
      have hU' : ∀ k ∈ integral σ K, ∀ y ∈ U, k • y ∈ U :=
        fun k hk => hU k.val hk
      change QuotientGroup.mk (b * a.val) ∈ locus K x U ↔ _
      rw [locus_iff hU, locus_iff hU', mul_inv_rev, mul_smul]
      rfl
  constructor
  · refine ⟨fun q hq => ⟨(hmem q).2 hq, bij.mapsTo (Set.mem_univ q)⟩,
      bij.injOn.mono (Set.subset_univ _), ?_⟩
    rintro q ⟨hqx, hq⟩
    obtain ⟨r, _, rfl⟩ := bij.surjOn hq
    exact ⟨r, (hmem r).1 hqx, rfl⟩
  · -- Commutation with the full stabilizer suffices for conjugation in both directions.
    intro _ hc
    obtain ⟨e, he⟩ := stabilizer_equiv hb x hc
    refine ⟨e, he, ?_⟩
    intro t q
    induction q using QuotientGroup.induction_on with
    | _ a =>
      change (QuotientGroup.mk (b * ((e t).val.val * a.val)) : G ⧸ K) =
        QuotientGroup.mk (t.val.val * (b * a.val))
      rw [he]
      congr 1
      group

end Langlands.TwistedCoset
