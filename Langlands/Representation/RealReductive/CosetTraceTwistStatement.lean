import Langlands.Representation.RealReductive.IntegratedOperator
import Mathlib.GroupTheory.SemidirectProduct

/-! # Integrated coset traces for equivalent character twists -/

open MeasureTheory

namespace Langlands.RealReductive

universe u v w s

/-- Transport of an integrated twisted trace under equivalence after tensoring by a
character of the semidirect product. The normal factor of the character goes into the
test. Its component value multiplies the trace. The sole trace-class hypothesis is on
the ordinary integrated operator for the first representation at the modified test. -/
def CosetTraceTwistStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {A : Type v} [Group A]
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {W : Type s} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {φ : A →* MulAut G} (P : (G ⋊[φ] A) →* (V →L[ℂ] V))
    (Q : (G ⋊[φ] A) →* (W →L[ℂ] W)) (χ : (G ⋊[φ] A) →* ℂˣ) (e : V ≃L[ℂ] W),
    (∀ p x, Q p (e x) = (χ p : ℂ) • e (P p x)) →
    ∀ (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
      (f : G → ℂ) (a : A),
      let fχ := fun g : G => (χ (SemidirectProduct.inl g) : ℂ) * f g
      let π := P.comp SemidirectProduct.inl
      let σ := Q.comp SemidirectProduct.inl
      (∃ t, HasTraceOn π H μ fχ t) →
      ∃ c, HasTwistedTraceOn π H μ fχ (P (SemidirectProduct.inr a)) c ∧
        HasTwistedTraceOn σ H μ f (Q (SemidirectProduct.inr a))
          ((χ (SemidirectProduct.inr a) : ℂ) * c)

open SemidirectProduct in
/-- For a character pulled back from the components and taking value minus one
on the chosen coset, the two traces on the same test are negatives. -/
theorem CosetTraceTwistStatement.of_sign (h : CosetTraceTwistStatement.{u,v,w,s})
    {G : Type u} [Group G] [TopologicalSpace G] {A : Type v} [Group A]
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {W : Type s} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {φ : A →* MulAut G} (P : (G ⋊[φ] A) →* (V →L[ℂ] V))
    (Q : (G ⋊[φ] A) →* (W →L[ℂ] W)) (χ : A →* ℂˣ) (e : V ≃L[ℂ] W)
    (he : ∀ p x, Q p (e x) = (χ p.right : ℂ) • e (P p x))
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    (f : G → ℂ) (a : A) (hs : (χ a : ℂ) = -1)
    (hf : ∃ t, HasTraceOn (P.comp inl) H μ f t) :
    ∃ c, HasTwistedTraceOn (P.comp inl) H μ f (P (inr a)) c ∧
        HasTwistedTraceOn (Q.comp inl) H μ f (Q (inr a)) (-c) := by
  have ht := h P Q (χ.comp rightHom) e he H μ f a
  simp only [MonoidHom.comp_apply, rightHom_inl, map_one, Units.val_one, one_mul,
    rightHom_inr, hs, neg_mul] at ht
  exact ht hf

end Langlands.RealReductive
