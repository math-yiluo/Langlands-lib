import Langlands.Endoscopy.Weighted.OrdinaryVariation
import Langlands.Endoscopy.StableOrbit.ParametrizationProof
import Langlands.Endoscopy.LocalDuality.TorusDualityProof

/-! # Ordinary classes relative to a fixed base point -/

namespace Langlands.Endoscopy.Weighted

open LocalDuality StableOrbit TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u v w r

section Orbit

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {A : Type v} [CommGroup A] [MulDistribMulAction Γ A]
  {B : Type w} [Group B] [MulDistribMulAction Γ B] {X : Type r}
  [MulAction Γ X] [MulAction B X] {x : MulAction.fixedPoints Γ X}
  {e : isotropy B x ≃* A} {m : Cocycle Γ B} {c g : B}

private theorem ordinary_unique {δ δ' : LocallyConstantH1 Γ A}
    (hδ : HasOrdinaryClass e m c g δ) (hδ' : HasOrdinaryClass e m c g δ') :
    δ = δ' := by
  obtain ⟨z, hz, rfl, hu⟩ := hδ
  obtain ⟨t, ht, rfl, hv⟩ := hδ'
  have hzt : z = t := by
    apply Subtype.ext
    funext σ
    exact e.symm.injective (Subtype.ext ((hu σ).trans (hv σ).symm))
  exact Subtype.ext (congrArg (Quotient.mk _) hzt)

variable [SMulDistribClass Γ B X] (h : ∀ b : B, IsLocallyConstant (fun σ : Γ => σ • b))
  (he : ∀ (σ : Γ) a, e (σ • a) = σ • e a)

include h he in
/-- The inverse of the class of the descent pair gives the base label.
A compatible lift represents the same descent class by the unit cocycle. -/
private theorem ordinary_base (hm : IsLocallyConstant m.val) {Z : X} (hc : c • Z = x.val)
    (hZ : ∀ σ, m.val σ • (σ • Z) = Z) :
    ∃ δ₀, HasOrdinaryClass e m c c⁻¹ δ₀ ∧
      ((∃ C : B, C • Z = x.val ∧ ∀ σ, m.val σ = C⁻¹ * (σ • C)) → δ₀ = 1) := by
  have hcx : c⁻¹ • x.val = Z := by rw [← hc, inv_smul_smul]
  let p : DescentPair B x := ⟨m, hm, Z, ⟨c⁻¹, hcx⟩, hZ⟩
  obtain ⟨D, _, hD, _⟩ := descent Γ B X x h
  refine ⟨(mapContinuousH1 e.toMonoidHom he (D (Quotient.mk _ p)))⁻¹, ?_, ?_⟩
  · obtain ⟨z, hz, hu, hclass⟩ := hD p c⁻¹ hcx
    have hrep : D (Quotient.mk _ p) = lcClass z hz := Subtype.ext hclass
    rw [hrep]
    refine ⟨invCocycle (mapCocycle e.toMonoidHom he z), (hz.comp e).inv, rfl, ?_⟩
    intro σ
    change (e.symm (e (z.val σ))⁻¹).val = _
    rw [map_inv, e.symm_apply_apply]
    change (z.val σ).val⁻¹ = _
    rw [hu]
    change (c⁻¹⁻¹ * m.val σ * (σ • c⁻¹))⁻¹ = _
    group
  · rintro ⟨C, hC, hmC⟩
    have hCx : C⁻¹ • x.val = Z := by rw [← hC, inv_smul_smul]
    obtain ⟨z, hz, hu, hclass⟩ := hD p C⁻¹ hCx
    have hrep : D (Quotient.mk _ p) = lcClass z hz := Subtype.ext hclass
    rw [hrep, inv_eq_one]
    apply Subtype.ext
    change Quotient.mk _ (mapCocycle e.toMonoidHom he z) = neutral Γ A
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext σ
    change e (z.val σ) = 1
    have hunit : z.val σ = 1 := by
      apply Subtype.ext
      rw [hu]
      change C⁻¹⁻¹ * m.val σ * (σ • C⁻¹) = 1
      rw [hmC, smul_inv']
      group
    rw [hunit, map_one]

/-- Multiply the base representative by the positive transporter cocycle
after changing coefficients to the abelian group. -/
private theorem ordinary_move {δ₀ : LocallyConstantH1 Γ A}
    (hδ₀ : HasOrdinaryClass e m c c⁻¹ δ₀) (b : Transporter B x) (hg : c * g = b.val⁻¹) :
    HasOrdinaryClass e m c g (mapContinuousH1 e.toMonoidHom he (invariant B x h b) * δ₀) := by
  obtain ⟨z, hz, rfl, hu⟩ := hδ₀
  let t := transporterCocycle B x b
  have ht : IsLocallyConstant t.val := IsLocallyConstant.desc t.val Subtype.val
    ((h b.val).comp (fun a => b.val⁻¹ * a)) Subtype.val_injective
  refine ⟨mulCocycle (mapCocycle e.toMonoidHom he t) z, (ht.comp e).mul hz, rfl, ?_⟩
  intro σ
  change (e.symm (e (t.val σ) * z.val σ)).val = _
  rw [map_mul, e.symm_apply_apply, Subgroup.coe_mul, hu]
  change b.val⁻¹ * (σ • b.val) * _ = _
  have hb : b.val = (c * g)⁻¹ := by rw [hg, inv_inv]
  rw [hb, smul_inv', smul_mul', smul_inv']
  group

private theorem invariant_eq_of_rationalClass (b b' : Transporter B x)
    (heq : rationalClass B x b = rationalClass B x b') :
    invariant B x h b = invariant B x h b' := by
  obtain ⟨D, hD⟩ := StableOrbit.parametrization Γ B X x h
  apply Subtype.ext
  exact (hD b).symm.trans ((congrArg (fun r => (D r).val.val) heq).trans (hD b'))

end Orbit

private theorem inverse_evaluation {D E P : Type*} [CommGroup D] [CommGroup E] [Group P]
    (d : D ≃* E) (f : P →* (E →* ℂˣ)) (κ : P) (δ δ₀ : D) :
    f κ ((d δ)⁻¹) / f κ ((d δ₀)⁻¹) = f κ⁻¹ (d (δ * δ₀⁻¹)) := by
  simp only [map_inv, map_mul, MonoidHom.inv_apply, div_eq_mul_inv]

/-- Ordinary class variation, its inverse character and the normalization
at a base point admitting a compatible lift. -/
theorem ordinaryVariation : OrdinaryVariationStatement.{u,w,r} := by
  intro F K _ _ _ _ _ _ _ T hT
  refine ⟨(torusDuality F K T hT).1.2.2.1, ?_⟩
  intro d κ s χ
  refine ⟨fun hd => ⟨κ⁻¹, fun _ => rfl, hd κ⁻¹⟩, ?_⟩
  intro B _ _ X _ _ _ x h e he
  constructor
  · intro b b' heq
    unfold transporterWeight
    rw [invariant_eq_of_rationalClass h b b' heq]
  intro m hm Z c hc hZ
  obtain ⟨δbase, hbase, hnorm⟩ := ordinary_base h he hm hc hZ
  refine ⟨⟨δbase, hbase, fun _ h' => ordinary_unique h' hbase⟩, ?_⟩
  intro δ₀ hδ₀
  constructor
  · intro hC
    have hunit := (ordinary_unique hδ₀ hbase).trans (hnorm hC)
    exact ⟨hunit, by rw [hunit, map_one, inv_one, map_one]⟩
  intro b g hg
  have hmove := ordinary_move h he hδ₀ b hg
  refine ⟨⟨_, hmove, fun _ h' => ordinary_unique h' hmove⟩, ?_⟩
  intro δ hδ
  have hrel : δ * δ₀⁻¹ = mapContinuousH1 e.toMonoidHom he (invariant B x h b) := by
    rw [ordinary_unique hδ hmove, mul_inv_cancel_right]
  refine ⟨hrel, ?_⟩
  unfold transporterWeight orbitWeight
  rw [← hrel]
  exact congrArg Units.val (inverse_evaluation d (torsionRestriction _) κ δ δ₀)

end Langlands.Endoscopy.Weighted
