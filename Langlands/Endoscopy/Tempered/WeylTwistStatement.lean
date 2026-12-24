import Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral
import Langlands.Representation.Induction.CharacterTwistProof

/-! # Twisting the normalized Weyl integral -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Induction GenericIntertwining
universe g v u

variable {G : Type g} [Group G]

/-- Common integral and continuation data along one complex line. The
factor includes the inverse normalization and any scalar on the lift. -/
structure WeylKernel (w : G) where
  N : Subgroup G
  N' : Subgroup G
  [meas : MeasurableSpace (WeylQuotient N N' w)]
  μ : Measure (WeylQuotient N N' w)
  deformation : ℂ → G → ℂ
  origin : ∀ g, deformation 0 g = 1
  factor : ℂ → ℂ
  domain : Set ℂ
  connected : IsPreconnected domain
  zero : 0 ∈ domain
  chamber : Set ℂ
  inside : chamber ⊆ domain
  chamber_open : IsOpen chamber
  nonempty : chamber.Nonempty

namespace WeylKernel
variable [TopologicalSpace G] [IsTopologicalGroup G] {w : G}
  {V : Type v} [AddCommGroup V] [Module ℂ V]

abbrev Sections (P : Subgroup G) (δ : SmoothCharacter ℂ P) (σ : Representation ℂ P V) :=
  SmoothFunctions P (twist δ.toMonoidHom σ)

/-- Each smooth dual coefficient is the analytic continuation of the
normalized absolutely convergent integral, evaluated at the origin. -/
def Realizes (D : WeylKernel w) {P : Subgroup G} (δ : SmoothCharacter ℂ P)
    (σ : Representation ℂ P V) (A : Sections P δ σ → G → V) : Prop :=
  letI := D.meas
  ∀ (f : Sections P δ σ) (g : G) (ℓ : SmoothDual σ),
    ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a D.domain ∧ a 0 = ℓ.val (A f g) ∧
      ∀ z ∈ D.chamber, ∃ F : WeylQuotient D.N D.N' w → ℂ,
        (∀ n : D.N', F (Quotient.mk _ n) =
          D.deformation z (w⁻¹ * n.val * g) * ℓ.val (f.val.val (w⁻¹ * n.val * g))) ∧
        Integrable F D.μ ∧ a z = D.factor z * ∫ y, F y ∂D.μ

end WeylKernel
open WeylKernel

/-- Induce a twisted isomorphism and compare unpaired operators represented
by one Weyl integral on the two inducing spaces. -/
def WeylTwistStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {Z : Type u} [AddCommGroup Z] [Module ℂ Z]
    (P : Subgroup G) (δ : SmoothCharacter ℂ P)
    (σ : Representation ℂ P V) (τ : Representation ℂ P Z)
    (χ : G →* ℂˣ) (e : V ≃ₗ[ℂ] Z),
    IsClosed (P : Set G) → IsSmooth τ → IsOpen (χ.ker : Set G) →
    (∀ (p : P) v, (χ p.val : ℂ) • e (σ p v) = τ p (e v)) →
    ∃ E : (twist χ (normalizedSmoothInduced P δ σ)).Equiv (normalizedSmoothInduced P δ τ),
      (∀ (f : Sections P δ σ) (g : G), (E f).val.val g = (χ g : ℂ) • e (f.val.val g)) ∧
      ∀ (w : G) (D : WeylKernel w) (A : Sections P δ σ → G → V) (B : Sections P δ τ → G → Z),
        D.N' ≤ χ.ker → D.Realizes δ σ A → D.Realizes δ τ B →
        ∀ f g, B (E f) g = (χ w⁻¹ : ℂ) • (χ g : ℂ) • e (A f g)

end Langlands.Endoscopy.Tempered
