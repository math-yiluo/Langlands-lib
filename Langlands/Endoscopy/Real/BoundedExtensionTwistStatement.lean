import Langlands.Endoscopy.Real.OuterCoset
import Langlands.Representation.RealReductive.CosetTraceTwistStatement
import Langlands.Representation.RealReductive.Representation

/-! # Arbitrary bounded extensions and their weighted integrated coset traces -/

open MeasureTheory SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u v w t

/-- Two extensions by bounded operators on the same space of an irreducible unitary
representation differ by a unique character of the component group. -/
def BoundedExtensionTwistStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {A : Type v} [Group A]
    {φ : A →* MulAut G} (π : HilbertRepresentation.{u,w} G),
    π.IsIrreducible → π.IsUnitary →
    ∀ P Q : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space),
      P.comp inl = π.action → Q.comp inl = π.action →
      ∃! χ : A →* ℂˣ, ∀ p x, Q p x = (χ p.right : ℂ) • P p x

/-- Given one labelled extension and any other bounded extension, choose the
unique comparing character. With the corresponding change of label, the weighted
traces of the two extensions agree on every test admitting the ordinary trace.
The test component is the inverse of the projection of the dual element. -/
theorem BoundedExtensionTwistStatement.weightedTrace (h : BoundedExtensionTwistStatement.{u,v,w})
    (ht : CosetTraceTwistStatement.{u,v,w,w})
    {G : Type u} [Group G] [TopologicalSpace G] {A : Type v} [Group A]
    {φ : A →* MulAut G} (π : HilbertRepresentation.{u,w} G)
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (P Q : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space))
    (hp : P.comp inl = π.action) (hq : Q.comp inl = π.action)
    {C : Type t} [Group C] {q : C →* A} {η : q.ker →* ℂˣ} (ρ : ComponentExtension q η) :
    ∃! χ : A →* ℂˣ, (∀ p x, Q p x = (χ p.right : ℂ) • P p x) ∧
      ∀ (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
        (f : G → ℂ) (s : C), (∃ t, HasTraceOn π.action H μ f t) →
        ∃ c d, HasTwistedTraceOn π.action H μ f (P (inr (q s)⁻¹)) c ∧
          HasTwistedTraceOn π.action H μ f (Q (inr (q s)⁻¹)) d ∧
          (ρ.val s : ℂ) * c = ((ρ.twist χ).val s : ℂ) * d := by
  obtain ⟨χ, hχ, huniq⟩ := h π hi hu P Q hp hq
  refine ⟨χ, ⟨hχ, ?_⟩, fun ψ hψ => huniq ψ hψ.1⟩
  intro H _ _ μ f s hf
  have htr := ht P Q (χ.comp rightHom) (ContinuousLinearEquiv.refl ℂ π.Space) hχ H μ f (q s)⁻¹
  simp only [MonoidHom.comp_apply, rightHom_inl, map_one, Units.val_one, one_mul,
    rightHom_inr, hp, hq] at htr
  obtain ⟨c, hP, hQ⟩ := htr hf
  refine ⟨c, _, hP, hQ, ?_⟩
  change (ρ.val s : ℂ) * c = ((χ (q s) * ρ.val s : ℂˣ) : ℂ) * ((χ (q s)⁻¹ : ℂ) * c)
  rw [Units.val_mul, mul_comm (χ (q s) : ℂ), mul_assoc, ← mul_assoc (χ (q s) : ℂ),
    ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mul]

end Langlands.Endoscopy.Real
