import Langlands.Endoscopy.CoTempered.WeylAdjoint

/-! # Continuation of adjointness along flat families of sections -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint
open Filter _root_.Topology MeasureTheory GenericIntertwining MaximalReflection
open scoped ComplexConjugate

universe u v

/-- An identity on a convergence region between the forward family at `s` and
its reverse at `-conj s` gives the adjoint law on the punctured imaginary axis.
The regularity hypothesis at nonzero imaginary parameters is uniform in the
flat sections. No value or regularity at zero of either operator is required. -/
def AdjointContinuationStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (D : Parabolic G) (K : Subgroup G) (ν : Measure G) [ν.IsHaarMeasure]
    (σ τ : ℂ → Representation ℂ D.M V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (e : ℂ → ℂ) (S A : Set ℂ)
    (R : ∀ s, (D.ind (σ s)).IntertwiningMap (D.ind (τ s)))
    (R' : ∀ s, (D.ind (τ s)).IntertwiningMap (D.ind (σ s))),
    IsCompact (K : Set G) → IsOpen (K : Set G) →
    (∀ x : G, ∃ (p : D.P) (k : K), x = p.val * k.val) → IsInner b →
    (∀ (z : ℂ) (f₁ : D.sections (σ z)), ∃ f, Flat D K σ f ∧ f z = f₁) →
    (∀ (z : ℂ) (g₁ : D.sections (τ z)), ∃ g, Flat D K τ g ∧ g z = g₁) →
    IsOpen S → IsPreconnected S → (0 : ℂ) ∈ S → A ⊆ S → IsOpen A → A.Nonempty →
    MeromorphicOn e S → AnalyticAt ℂ e 0 →
    (∀ f, Flat D K σ f → ∀ x ω, MeromorphicOn (coeff R f x ω) S) →
    (∀ g, Flat D K τ g → ∀ x ω, ∀ s ∈ S, MeromorphicAt (coeff R' g x ω) (-conj s)) →
    (∀ᶠ s in imaginaryAxis,
      (∀ f, Flat D K σ f → ∀ x ω, AnalyticAt ℂ (coeff R f x ω) s) ∧
      (∀ g, Flat D K τ g → ∀ x ω, AnalyticAt ℂ (coeff R' g x ω) s)) →
    (∀ s ∈ A, ∀ f g, cross K ν b (e s • R s f) g = cross K ν b f (R' (-conj s) g)) →
    ∀ᶠ s in imaginaryAxis, ∀ f g,
      pairing K ν b _ (e s • R s f) g = pairing K ν b _ f (R' s g)

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint
