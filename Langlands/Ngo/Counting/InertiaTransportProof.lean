import Langlands.Ngo.Counting.InertiaTransport

namespace Langlands.Ngo.Counting

open MulAction Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v w r l m

private lemma same_conjugation {G : Type l} [Group G] {Y : Type m} [MulAction G Y] {y : Y}
    (hc : ∀ a d : stabilizer G y, Commute a d) (p q : G) (he : p • y = q • y)
    (a : G) (ha : a • y = y) : p * a * p⁻¹ = q * a * q⁻¹ := by
  let t : stabilizer G y := ⟨q⁻¹ * p, by
    change (q⁻¹ * p) • y = y
    rw [mul_smul, he, inv_smul_smul]⟩
  have h := congrArg Subtype.val (hc t ⟨a, ha⟩).eq
  change q⁻¹ * p * a = a * (q⁻¹ * p) at h
  calc
    p * a * p⁻¹ = q * (q⁻¹ * p * a) * p⁻¹ := by group
    _ = q * a * q⁻¹ := by rw [h]; group

/-- A correction by the isotropy gives inertia descent without changing the
identification of the rational centralizer. -/
theorem inertiaTransport : InertiaTransportStatement.{u,v,w,r,l,m} := by
  intro Γ _ _ I B _ _ X _ _ _ x h A _ _ ι hι hv G _ Q J E hE Y _ f y hf hc
  have lift (b : Transporter B x) : ∃ u : fixedGroup I B, u.val • x.val = b.val • x.val := by
    let z := transporterCocycle B x b
    have hz : IsLocallyConstant z.val := IsLocallyConstant.desc _ Subtype.val
      ((h b.val).comp (fun a => b.val⁻¹ * a)) Subtype.val_injective
    obtain ⟨a, ha⟩ := hv (mapCocycle ι.toMonoidHom hι z) (hz.comp ι)
    obtain ⟨d, rfl⟩ := ι.surjective a
    refine ⟨⟨b.val * d.val, ?_⟩, ?_⟩
    · intro i
      have hi : z.val i.val = d * (i.val • d)⁻¹ := by
        apply ι.injective
        rw [map_mul, map_inv, hι]
        exact ha i
      have eq := congrArg Subtype.val hi
      change b.val⁻¹ * (i.val • b.val) = d.val * (i.val • d.val)⁻¹ at eq
      change i.val • (b.val * d.val) = b.val * d.val
      rw [smul_mul', inv_mul_eq_iff_eq_mul.mp eq]
      group
    · change (b.val * d.val) • x.val = b.val • x.val
      rw [mul_smul, show d.val • x.val = x.val from d.property]
  constructor
  · intro p
    constructor
    · rintro ⟨b, hb⟩
      change b • x.val = p.val at hb
      obtain ⟨u, hu⟩ := lift ⟨b, by rw [hb]; exact p.property⟩
      exact ⟨u, (hf u p).mp (hu.trans hb)⟩
    · rintro ⟨u, hu⟩
      exact ⟨u.val, (hf u p).mpr hu⟩
  let res : fixedGroup Γ B → fixedGroup I B := fun d => ⟨d.val, fun i => d.property i.val⟩
  have hj (a : stabilizer Q y) : J (res (E.symm a.val)) = a.val.val := by
    rw [hE (E.symm a.val) _ rfl, E.apply_symm_apply]
  let κ : stabilizer Q y →* isotropy B x :=
    { toFun := fun a => ⟨(E.symm a.val).val, by
        apply (hf (res (E.symm a.val)) x).mpr
        rw [hj]
        exact a.property⟩
      map_one' := Subtype.ext (congrArg (fun z : fixedGroup Γ B => z.val) (map_one E.symm))
      map_mul' := fun a b => Subtype.ext (congrArg (fun z : fixedGroup Γ B => z.val) (map_mul E.symm a.val b.val)) }
  refine ⟨κ, fun _ => rfl, ?_⟩
  intro b g hg a d hd
  obtain ⟨u, hu⟩ := lift b
  have hcB (c t : stabilizer B x.val) : Commute c t := by
    change Commute (show isotropy B x from c) (show isotropy B x from t)
    unfold Commute SemiconjBy
    apply ι.injective
    rw [map_mul, map_mul, mul_comm]
  have he : (u * res (E.symm a.val) * u⁻¹).val = d.val := by
    rw [hd]
    exact same_conjugation hcB u.val b.val hu (κ a).val (κ a).property
  rw [← hE d _ he, map_mul, map_mul, map_inv, hj]
  apply same_conjugation hc _ _ _ _ a.property
  rw [hg]
  exact (hf u _).mp hu

end Langlands.Ngo.Counting
