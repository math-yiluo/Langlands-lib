import Langlands.Endoscopy.Weighted.SimplyConnectedOrbits

/-! # Representatives for the refined rational Lie orbits -/

namespace Langlands.Endoscopy.Weighted

open MulAction

universe u v w z i

variable {R : Type u} {S : Type v} {V : Type w} [Group R] [Group S] [MulAction R V]

private theorem inv_transporter_smul {π : S →* R} {x : V} (c : SCOrbitIndex π x) :
    (scOrbitTransporter π x c)⁻¹ • x = c.out.val := by
  rw [scOrbitTransporter, inv_inv]
  exact Classical.choose_spec (mem_orbit_iff.mp c.out.property)

/-- Adjoining a subgroup acting trivially preserves each `H`-orbit. -/
private theorem smul_mem_orbit_of_mem_sup {H Z : Subgroup R}
    (hZ : ∀ r ∈ Z, ∀ x : V, r • x = x) {r : R} (hr : r ∈ H ⊔ Z) (x : V) :
    r • x ∈ orbit H x := by
  rw [Subgroup.sup_eq_closure] at hr
  induction hr using Subgroup.closure_induction generalizing x with
  | mem r hr =>
    rcases hr with hr | hr
    · exact mem_orbit x (⟨r, hr⟩ : H)
    · rw [hZ r hr x]
      exact mem_orbit_self x
  | one =>
    rw [one_smul]
    exact mem_orbit_self x
  | mul r s _ _ ihr ihs =>
    rw [mul_smul]
    exact mem_orbit_trans (ihr (s • x)) (ihs x)
  | inv r _ ihr =>
    apply mem_orbit_symm.mpr
    simpa only [smul_inv_smul] using ihr (r⁻¹ • x)

private theorem finite_scOrbitIndex (π : S →* R) (Z : Subgroup R)
    (hZ : ∀ r ∈ Z, ∀ x : V, r • x = x) [(π.range ⊔ Z).FiniteIndex] (x : V) :
    Finite (SCOrbitIndex π x) := by
  refine Finite.of_injective
    (fun c => QuotientGroup.mk (s := π.range ⊔ Z) (scOrbitTransporter π x c)) ?_
  intro c d h
  apply Quotient.out_equiv_out.mp
  change c.out.val ∈ orbit π.range d.out.val
  have hmem := smul_mem_orbit_of_mem_sup hZ (QuotientGroup.eq.mp h) d.out.val
  rw [mul_smul, ← inv_transporter_smul d, smul_inv_smul, inv_transporter_smul c,
    inv_transporter_smul d] at hmem
  exact hmem

/-- Refine the original orbits by the image of the cover and project the resulting
representatives, with the inverse transporter acting on the projected point. -/
theorem simplyConnectedOrbits : SimplyConnectedOrbitsStatement.{u,v,w,z,i} := by
  intro R S V W I _ _ _ _ π C pr X hC heq hinj hX
  have hmem (i : I) (c : SCOrbitIndex π (X i)) : c.out.val ∈ C := by
    rw [← inv_transporter_smul c]
    exact hC _ _ (hX.mem i)
  have hpoint (i : I) (c : SCOrbitIndex π (X i)) :
      scOrbitPoint π pr X ⟨i, c⟩ = pr c.out.val := by
    change (scOrbitTransporter π (X i) c)⁻¹ • pr (X i) = _
    rw [← heq, inv_transporter_smul]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨i, c⟩
    exact ⟨c.out.val, hmem i c, (hpoint i c).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hX.covers x hx
    let c : SCOrbitIndex π (X i) := Quotient.mk _ ⟨x, hi⟩
    have hc : x ∈ orbit π.range c.out.val := Quotient.exact c.out_eq.symm
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp hc
    refine ⟨⟨i, c⟩, mem_orbit_iff.mpr ⟨g, ?_⟩⟩
    rw [hpoint, subgroup_smul_def, ← heq, ← subgroup_smul_def g, hg]
  · rintro ⟨i, c⟩ ⟨j, d⟩ hd
    rw [hpoint, hpoint] at hd
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp hd
    rw [subgroup_smul_def, ← heq] at hg
    have horb : d.out.val ∈ orbit π.range c.out.val :=
      mem_orbit_iff.mpr ⟨g, hinj (hC g.val _ (hmem i c)) (hmem j d) hg⟩
    have hij : i = j := hX.separates i j (mem_orbit_trans (mem_orbit_symm.mp d.out.property)
      (mem_orbit_trans (mem_orbit_of_mem_orbit_subgroup horb) c.out.property))
    subst j
    have hdc : d = c := Quotient.out_equiv_out.mp horb
    rw [hdc]
  · intro i c d h
    apply Quotient.out_injective
    apply Subtype.ext
    rw [← inv_transporter_smul c, ← inv_transporter_smul d, h]
  · intro Z hZ hindex hI
    have : ∀ i, Finite (SCOrbitIndex π (X i)) := fun i => finite_scOrbitIndex π Z hZ (X i)
    infer_instance

end Langlands.Endoscopy.Weighted
