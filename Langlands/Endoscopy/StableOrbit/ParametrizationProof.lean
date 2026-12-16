import Langlands.Endoscopy.StableOrbit.DescentProof

namespace Langlands.Endoscopy.StableOrbit
open TwistedConjugacy

universe u v w

variable {Γ : Type u} {G : Type v} {X : Type w} [Group Γ] [TopologicalSpace Γ]
  [Group G] [MulDistribMulAction Γ G] [MulAction Γ X] [MulAction G X]
  {x : MulAction.fixedPoints Γ X} [SMulDistribClass Γ G X]

private def neutralPair (y : RationalPoint G x) : DescentPair G x where
  cocycle := ⟨fun _ => 1, by simp⟩
  locallyConstant := IsLocallyConstant.const 1
  point := y.val
  mem := y.property.1
  fixed σ := (one_smul G _).trans (y.property.2 σ)

omit [SMulDistribClass Γ G X] in
private theorem neutralPair_eq (y z : RationalPoint G x) :
    (Quotient.mk _ (neutralPair y) : DescentClasses G x) = Quotient.mk _ (neutralPair z) ↔
    MulAction.orbitRel (fixedGroup Γ G) X y.val z.val := by
  constructor
  · intro h
    obtain ⟨b, hp, hc⟩ := Quotient.exact h
    refine ⟨⟨b, ?_⟩, ?_⟩
    · intro σ
      have e : (1 : G) = b⁻¹ * 1 * (σ • b) := hc σ
      rw [mul_one, eq_inv_mul_iff_mul_eq, mul_one] at e
      exact e.symm
    · change b • z.val = y.val
      change z.val = b⁻¹ • y.val at hp
      rw [hp, smul_inv_smul]
  · rintro ⟨b, hb⟩
    change b.val • z.val = y.val at hb
    refine Quotient.sound ⟨b.val, ?_, ?_⟩
    · change z.val = b.val⁻¹ • y.val
      rw [← hb, inv_smul_smul]
    · intro σ
      change (1 : G) = b.val⁻¹ * 1 * (σ • b.val)
      rw [b.property σ, mul_one, inv_mul_cancel]

private def liftRational : RationalClasses G x → DescentClasses G x :=
  Quotient.lift (fun y => Quotient.mk _ (neutralPair y))
    (fun y z => (neutralPair_eq y z).mpr)

omit [SMulDistribClass Γ G X] in
private theorem liftRational_injective :
    Function.Injective (liftRational (G := G) (x := x)) := by
  intro a c
  induction a using Quotient.inductionOn with
  | _ y =>
    induction c using Quotient.inductionOn with
    | _ z => exact fun h => Quotient.sound ((neutralPair_eq y z).mp h)

private theorem liftRational_surj (d : DescentClasses G x)
    (hd : (forgetPoint G x d).val = neutral Γ G) :
    ∃ c : RationalClasses G x, liftRational c = d := by
  induction d using Quotient.inductionOn with
  | _ p =>
    obtain ⟨b, hb⟩ := Quotient.exact hd
    have hmem : b⁻¹ • p.point ∈ MulAction.orbit G x.val := by
      obtain ⟨g, hg⟩ := p.mem
      exact ⟨b⁻¹ * g, (mul_smul b⁻¹ g x.val).trans (congrArg (b⁻¹ • ·) hg)⟩
    have hfixed : b⁻¹ • p.point ∈ MulAction.fixedPoints Γ X := by
      intro σ
      have e : (1 : G) = b⁻¹ * p.cocycle.val σ * (σ • b) := hb σ
      rw [← mul_inv_eq_iff_eq_mul, one_mul] at e
      rw [smul_distrib_smul σ b⁻¹ p.point, smul_inv', e, mul_smul, p.fixed σ]
    let y : RationalPoint G x := ⟨b⁻¹ • p.point, hmem, hfixed⟩
    exact ⟨Quotient.mk _ y, (Quotient.sound ⟨b, rfl, hb⟩ :
      (Quotient.mk _ p : DescentClasses G x) = Quotient.mk _ (neutralPair y)).symm⟩

theorem parametrization : ParametrizationStatement.{u, v, w} := by
  intro Γ G X _ _ _ _ _ _ _ x h
  obtain ⟨e, he, _, htriv⟩ := descent Γ G X x h
  have neutral_lift (a : RationalClasses G x) :
      includeH1 G x (e (liftRational a)).val = neutral Γ G := by
    rw [he]
    induction a using Quotient.inductionOn with
    | _ y => rfl
  let F : RationalClasses G x → Kernel G x := fun a => ⟨e (liftRational a), neutral_lift a⟩
  have hf : Function.Bijective F := by
    constructor
    · intro a c hac
      exact liftRational_injective (e.injective (congrArg Subtype.val hac))
    · intro c
      have hc : (forgetPoint G x (e.symm c.val)).val = neutral Γ G := by
        rw [← he, e.apply_symm_apply]
        exact c.property
      obtain ⟨a, ha⟩ := liftRational_surj _ hc
      exact ⟨a, Subtype.ext ((congrArg e ha).trans (e.apply_symm_apply _))⟩
  exact ⟨Equiv.ofBijective F hf, htriv⟩

end Langlands.Endoscopy.StableOrbit
