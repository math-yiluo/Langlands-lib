import Langlands.Endoscopy.TwistedConjugacy.TransporterChange
import Langlands.Endoscopy.TwistedConjugacyReconstruction

namespace Langlands.Endoscopy.TwistedConjugacy

universe u v w

/-- The boundary of a transporter classifies rational conjugacy classes in
one geometric orbit and takes the base class to the neutral kernel element. -/
theorem parametrization : ParametrizationStatement.{u,v,w} := by
  intro Γ G X _ _ _ _ D
  have classes : Function.Surjective D.rationalClass := by
    intro q
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨x, hx⟩ := p.property.1
    change D.space.conj x D.base = p.val at hx
    have fixed : D.space.conj x D.base ∈ MulAction.fixedPoints Γ X := hx.symm ▸ p.property.2
    exact ⟨⟨x, fixed⟩, congrArg (Quotient.mk D.rationalSetoid) (Subtype.ext hx)⟩
  obtain ⟨rep, hrep⟩ := classes.hasRightInverse
  let f : D.RationalClasses → D.Kernel := D.invariant ∘ rep
  have hf (x : D.Transporter) : f (D.rationalClass x) = D.invariant x := by
    obtain ⟨r, hr, he⟩ := Quotient.exact (hrep (D.rationalClass x))
    exact (transporterChange D (rep (D.rationalClass x)) x ⟨r, hr⟩ he).2
  have inj : Function.Injective f := by
    intro p q h
    obtain ⟨x, rfl⟩ := classes p
    obtain ⟨y, rfl⟩ := classes q
    rw [hf, hf] at h
    obtain ⟨a, ha⟩ := Quotient.exact (congrArg Subtype.val h)
    let r := x.val⁻¹ * (a.val * y.val)
    have hr : r ∈ fixedGroup Γ G := by
      intro σ
      have hz : y.val * (σ • y.val)⁻¹ =
          a.val⁻¹ * (x.val * (σ • x.val)⁻¹) * σ • a.val := congrArg Subtype.val (ha σ)
      calc
        σ • r = x.val⁻¹ * (a.val * (y.val * (σ • y.val)⁻¹)) * (σ • y.val) := by
          rw [hz]
          simp only [r, smul_mul', smul_inv']
          group
        _ = r := by unfold r; group
    have haδ : D.space.conj a.val D.base = D.base := a.property
    apply Quotient.sound
    refine ⟨r, hr, ?_⟩
    change D.space.conj r (D.space.conj x.val D.base) = D.space.conj y.val D.base
    rw [← D.space.conj_mul, show x.val * r = a.val * y.val from mul_inv_cancel_left _ _,
      D.space.conj_mul, haδ]
  have surj : Function.Surjective f := by
    rintro ⟨k, hk⟩
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective k
    obtain ⟨x, hx⟩ := (reconstruction D z).1.mp hk
    obtain ⟨fixed, hz⟩ := (reconstruction D z).2 x hx
    refine ⟨D.rationalClass ⟨x, fixed⟩, ?_⟩
    rw [hf]
    exact Subtype.ext (congrArg (Quotient.mk (cohomologySetoid Γ D.centralizer)) hz)
  refine ⟨Equiv.ofBijective f ⟨inj, surj⟩, hf, (hf D.identity).trans ?_⟩
  apply Subtype.ext
  apply congrArg (Quotient.mk (cohomologySetoid Γ D.centralizer))
  apply Subtype.ext
  funext σ
  apply Subtype.ext
  change (1 : G) * (σ • (1 : G))⁻¹ = 1
  simp

end Langlands.Endoscopy.TwistedConjugacy
