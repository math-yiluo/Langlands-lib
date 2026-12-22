import Langlands.Topology.ComplexCharacterExtension
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Module.Torsion.Field

/-! # Vanishing of the double average by descent of a character -/

noncomputable section

namespace Langlands.Stabilization.Descent

universe u v w

/-- The sum in VII.7.1(3) at a fixed auxiliary set of places, with the weight
included in the summand and the local quotients allowed to vary with `d`. -/
def descentAverage {D : Type u} [Fintype D] {U : D → Type v} [∀ d, Fintype (U d)]
    {E : Type w} [AddCommGroup E] [Module ℂ E] (a : ∀ d, U d → E) : E :=
  ∑ d, (Nat.card (U d) : ℂ)⁻¹ • ∑ u, a d u

/-- The two character sums and the extension to `Q` in VII.7.4, VII.7.8–9.
The transfer identities, generation, exactness and duality are inputs. -/
def DescentVanishingStatement : Prop :=
  ∀ (D : Type u) [Fintype D] (U : D → Type v) [∀ d, Group (U d)] [∀ d, Fintype (U d)]
    (E : Type w) [AddCommGroup E] [Module ℂ E] (a : ∀ d, U d → E) (z : D → E) (z₀ : E)
    (I : Type u) [Group I] (ω ωH : I →* ℂˣ) (M V : Subgroup I)
    (s : ∀ d, U d → I) (σ : ∀ d, U d →* ℂˣ),
    (∀ d, M ⊔ V ⊔ Subgroup.closure (Set.range (s d)) = ⊤) →
    (∀ x ∈ M, ω x = ωH x) →
    (∀ x ∈ V, ∀ d, (ω x : ℂ) • z d = (ωH x : ℂ) • z d) →
    (∀ d u, σ d u = ω (s d u) / ωH (s d u)) →
    (∀ d u, a d u = (σ d u : ℂ) • z d) →
    ∀ (A : Type u) [CommGroup A] [Fintype A] (e : D ≃ A)
      (T Q : Type u) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
      [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      (qInf : A →* T) (q₀ : T →ₜ* Q)
      (Q₁ Q₂ Q₃ : Type u) [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃]
      (i₁ : Q₁ →* T) (i₂ : Q₂ →* T) (i₃ : Q₃ →* T) (ω₁ : Q₁ →* ℂˣ) (ω₂ : Q₂ →* ℂˣ),
    qInf.range = q₀.toMonoidHom.ker → IsOpenMap q₀ →
    (ω = ωH → ∃ η : T →ₜ* ℂˣ,
      η.toMonoidHom.comp i₁ = ω₁ ∧ η.toMonoidHom.comp i₂ = ω₂ ∧ η.toMonoidHom.comp i₃ = 1 ∧
      ∀ d, z d = (↑(η (qInf (e d)))⁻¹ : ℂ) • z₀) →
    ∀ (P J : Type u) (dual : P → (Q →ₜ* ℂˣ)) (p : J → P),
    Function.Surjective dual →
    (∀ b, (dual b).toMonoidHom.comp (q₀.toMonoidHom.comp i₁) = ω₁ →
      (dual b).toMonoidHom.comp (q₀.toMonoidHom.comp i₂) = ω₂ →
      (dual b).toMonoidHom.comp (q₀.toMonoidHom.comp i₃) = 1 → b ∈ Set.range p) →
    (descentAverage a ≠ 0 → ω = ωH ∧ (∀ d, z d = z₀) ∧ ∃ j,
      (dual (p j)).toMonoidHom.comp (q₀.toMonoidHom.comp i₁) = ω₁ ∧
      (dual (p j)).toMonoidHom.comp (q₀.toMonoidHom.comp i₂) = ω₂ ∧
      (dual (p j)).toMonoidHom.comp (q₀.toMonoidHom.comp i₃) = 1) ∧
    (IsEmpty J → descentAverage a = 0)

end Langlands.Stabilization.Descent
