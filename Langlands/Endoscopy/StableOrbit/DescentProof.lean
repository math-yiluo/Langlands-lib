import Langlands.Endoscopy.StableOrbit.Descent

namespace Langlands.Endoscopy.StableOrbit
open TwistedConjugacy

universe u v w

variable {Γ : Type u} {G : Type v} {X : Type w} [Group Γ] [TopologicalSpace Γ]
  [Group G] [MulDistribMulAction Γ G] [MulAction Γ X] [MulAction G X]
  {x : MulAction.fixedPoints Γ X} [SMulDistribClass Γ G X]

private def atBase (x : MulAction.fixedPoints Γ X) (z : Cocycle Γ (isotropy G x))
    (hz : IsLocallyConstant z.val) : DescentPair G x where
  cocycle := includeCocycle G x z
  locallyConstant := hz.comp Subtype.val
  point := x.val
  mem := ⟨1, one_smul G _⟩
  fixed σ := by rw [x.property σ]; exact (z.val σ).property

private theorem atBase_eq (z t : Cocycle Γ (isotropy G x)) (hz : IsLocallyConstant z.val)
    (ht : IsLocallyConstant t.val) :
    (Quotient.mk _ (atBase x z hz) : DescentClasses G x) = Quotient.mk _ (atBase x t ht) ↔
    (Quotient.mk _ z : H1 Γ (isotropy G x)) = Quotient.mk _ t := by
  constructor
  · intro h
    obtain ⟨b, hb, hc⟩ := Quotient.exact h
    change x.val = b⁻¹ • x.val at hb
    have hbx : b • x.val = x.val := by rw [hb, smul_inv_smul, ← hb]
    exact Quotient.sound ⟨⟨b, hbx⟩, fun σ => Subtype.ext (hc σ)⟩
  · intro h
    obtain ⟨b, hb⟩ := Quotient.exact h
    have hbx : b.val⁻¹ • x.val = x.val := (isotropy G x).inv_mem b.property
    exact Quotient.sound ⟨b.val, hbx.symm, fun σ => congrArg Subtype.val (hb σ)⟩

private theorem moveToBase (h : ∀ g : G, IsLocallyConstant (fun σ : Γ => σ • g))
    (p : DescentPair G x) (g : G) (hg : g • x.val = p.point) :
    ∃ (z : Cocycle Γ (isotropy G x)) (hz : IsLocallyConstant z.val),
      (∀ σ : Γ, (z.val σ).val = g⁻¹ * p.cocycle.val σ * (σ • g)) ∧
      (Quotient.mk _ p : DescentClasses G x) = Quotient.mk _ (atBase x z hz) := by
  let f : Γ → isotropy G x := fun σ => ⟨g⁻¹ * p.cocycle.val σ * (σ • g), by
    change (g⁻¹ * p.cocycle.val σ * (σ • g)) • x.val = x.val
    have hp := p.fixed σ
    rw [← hg, smul_distrib_smul σ g x.val, x.property σ] at hp
    rw [mul_smul, mul_smul, hp, inv_smul_smul]⟩
  have hf : IsLocallyConstant f := by
    exact IsLocallyConstant.desc f Subtype.val
      ((p.locallyConstant.comp (fun a => g⁻¹ * a)).mul (h g)) Subtype.val_injective
  have hc (σ τ : Γ) : f (σ * τ) = f σ * σ • f τ := by
    apply Subtype.ext
    change g⁻¹ * p.cocycle.val (σ * τ) * ((σ * τ) • g) =
      g⁻¹ * p.cocycle.val σ * (σ • g) * (σ • (g⁻¹ * p.cocycle.val τ * (τ • g)))
    rw [p.cocycle.property σ τ, mul_smul, smul_mul', smul_mul', smul_inv']
    group
  refine ⟨⟨f, hc⟩, hf, fun _ => rfl, Quotient.sound ⟨g, ?_, fun _ => rfl⟩⟩
  change x.val = g⁻¹ • p.point
  rw [← hg, inv_smul_smul]

theorem descent : DescentStatement.{u, v, w} := by
  intro Γ G X _ _ _ _ _ _ _ x h
  let L := LocallyConstantH1 Γ (isotropy G x)
  choose z hzc using fun c : L => c.property
  let F : L → DescentClasses G x := fun c => Quotient.mk _ (atBase x (z c) (hzc c).1)
  have hF (c : L) (t : Cocycle Γ (isotropy G x)) (ht : IsLocallyConstant t.val) :
      F c = Quotient.mk _ (atBase x t ht) ↔ c.val = Quotient.mk _ t := by
    exact (atBase_eq (z c) t (hzc c).1 ht).trans (by rw [(hzc c).2])
  have hbij : Function.Bijective F := by
    constructor
    · intro c d hcd
      exact Subtype.ext (((hF c (z d) (hzc d).1).mp hcd).trans (hzc d).2)
    · intro q
      induction q using Quotient.inductionOn with
      | _ p =>
        obtain ⟨g, hg⟩ := p.mem
        obtain ⟨t, ht, _, he⟩ := moveToBase h p g hg
        exact ⟨⟨Quotient.mk _ t, t, ht, rfl⟩, ((hF _ t ht).mpr rfl).trans he.symm⟩
  let e := Equiv.ofBijective F hbij
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨a, rfl⟩ := e.surjective c
    rw [e.symm_apply_apply, ← (hzc a).2]
    rfl
  · intro p g hg
    obtain ⟨t, ht, hval, he⟩ := moveToBase h p g hg
    refine ⟨t, ht, hval, (hF _ t ht).mp ?_⟩
    exact (e.apply_symm_apply _).trans he
  · intro g
    obtain ⟨t, ht, hval, he⟩ := moveToBase h (trivialPair G x g) g.val rfl
    refine ((hF _ t ht).mp ((e.apply_symm_apply _).trans he)).trans ?_
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext σ
    apply Subtype.ext
    change (t.val σ).val = g.val⁻¹ * (σ • g.val)
    rw [hval]
    change g.val⁻¹ * 1 * (σ • g.val) = _
    rw [mul_one]

end Langlands.Endoscopy.StableOrbit
