import Langlands.Endoscopy.Real.ExtensionTransportStatement
import Langlands.Endoscopy.Real.BoundedExtensionTwistStatement

/-! # Labels and integrated characters in a stable extension fibre -/

open MeasureTheory SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u v w s t

section
variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type v} [Group A] [TopologicalSpace A] {φ : A →* MulAut G}
  {C : Type t} [Group C] {q : C →* A} {η : q.ker →* ℂˣ}
  (π : HilbertRepresentation.{u,w} G)
  (R : ComponentExtension q η → HilbertRepresentation.{max u v,s} (G ⋊[φ] A))

/-- A bounded extension on the fixed space with the indicated label, as detected
by continuous equivalence to the given representative on the whole group. -/
def IsPacketExtension (ρ : ComponentExtension q η)
    (P : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space)) : Prop :=
  P.comp inl = π.action ∧ ∃ e : π.Space ≃L[ℂ] (R ρ).Space,
    ∀ p x, e (P p x) = (R ρ).action p (e x)

/-- One term in the character relation, with an existential choice of extension. -/
def HasPacketTerm (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    (f : G → ℂ) (r : C) (z : ℂ) : Prop :=
  ∃ ρ P c, IsPacketExtension π R ρ P ∧
    HasTwistedTraceOn π.action H μ f (P (inr (q r)⁻¹)) c ∧ z = (ρ.val r : ℂ) * c

/-- Nonempty extension fibre, bijection in both directions and a well-defined
weighted trace for each test admitting the ordinary trace. -/
def HasStableExtensionFibre : Prop :=
  Nonempty (ComponentExtension q η) ∧
  (∀ ρ, ∃! P, IsPacketExtension π R ρ P) ∧
  (∀ P : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space), P.comp inl = π.action →
    ∃! ρ, IsPacketExtension π R ρ P) ∧
  ∀ (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    (f : G → ℂ) (r : C), (∃ t, HasTraceOn π.action H μ f t) →
    ∃! z, HasPacketTerm π R H μ f r z

/-- Compute a given term with any prescribed bounded extension of the fixed action. -/
theorem HasStableExtensionFibre.evaluate (h : HasStableExtensionFibre π R)
    (ht : CosetTraceTwistStatement.{u,v,w,w})
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    (f : G → ℂ) (r : C) (hf : ∃ t, HasTraceOn π.action H μ f t)
    {z : ℂ} (hz : HasPacketTerm π R H μ f r z)
    (P : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space)) (hp : P.comp inl = π.action) :
    ∃ ρ c, IsPacketExtension π R ρ P ∧
      HasTwistedTraceOn π.action H μ f (P (inr (q r)⁻¹)) c ∧ z = (ρ.val r : ℂ) * c := by
  obtain ⟨ρ, hρ, -⟩ := h.2.2.1 P hp
  have hi := ht P P 1 (ContinuousLinearEquiv.refl ℂ π.Space)
    (by intro p x; simp) H μ f (q r)⁻¹
  simp only [MonoidHom.one_apply, Units.val_one, one_mul, hp] at hi
  obtain ⟨c, hc, -⟩ := hi hf
  exact ⟨ρ, c, hρ, hc, (h.2.2.2 H μ f r hf).unique hz ⟨ρ, P, c, hρ, hc, rfl⟩⟩
end

/-- In the stable case of index two, containment on restriction and compatibility
with character twists up to equivalence suffice for the full fibre comparison. -/
def StableExtensionFibreStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : Type v} [Group A] [TopologicalSpace A] [DiscreteTopology A]
    (a : A) (_ : a ≠ 1) (_ : ∀ b : A, b = 1 ∨ b = a)
    (φ : A →* MulAut G) (_ : Continuous (φ a : G → G))
    {C : Type t} [CommGroup C] [Finite C] (q : C →* A), Function.Surjective q →
    ∀ (η : q.ker →* ℂˣ) (π : HilbertRepresentation.{u,w} G),
    π.IsIrreducible → π.IsUnitary →
    (∃ U : π.Space ≃ₗᵢ[ℂ] π.Space, ∀ g x, U (π.action g x) = π.action (φ a g) (U x)) →
    ∀ R : ComponentExtension q η → HilbertRepresentation.{max u v,s} (G ⋊[φ] A),
      (∀ ρ, (R ρ).IsIrreducible ∧ (R ρ).IsUnitary) →
      (∀ ρ, ∃ j : π.Space →ₗᵢ[ℂ] (R ρ).Space,
        ∀ g x, j (π.action g x) = (R ρ).action (inl g) (j x)) →
      MatchesUpToEquivalence R → HasStableExtensionFibre π R

end Langlands.Endoscopy.Real
