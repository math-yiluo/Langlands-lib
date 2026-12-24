import Langlands.Stabilization.Descent.DescentProjection
import Langlands.Topology.ComplexCharacterExtension

/-! # The dual cocycle and the character of the three-factor quotient -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Endoscopy.TwistedConjugacy

universe u v

/-- Dual cocycle comparison and descent of the character in VII.7.8(2)–(3). -/
def DescentCharacterStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (D : CoeffComplex Γ) [Subsingleton D.A]
    (H : Type u) [Group H] [MulDistribMulAction Γ H] (j : D.B →* H) (s : D.B) (m : Γ → H),
    Function.Injective j → (Subgroup.center H).comap j ≤ D.g.ker →
    IsLocallyConstant (fun σ => D.β σ s) →
    (∀ σ, Commute (m σ) (j s)) →
    (∀ σ x, j (D.β σ x) = m σ * (σ • j x) * (m σ)⁻¹) →
    (∀ σ, boundary Γ (j s) σ ∈ Subgroup.center H) →
    (∀ σ, D.γ σ (D.g s) = D.g s) ∧
    ∃ z t : D.cycles,
      z.val.1 = 1 ∧ z.val.2.2 = 1 ∧
      (∀ σ, z.val.2.1 σ = s / D.β σ s ∧ j (z.val.2.1 σ) = boundary Γ (j s) σ) ∧
      t.val = (1, 1, D.g s) ∧ D.classOf z = D.classOf t ∧
      ∀ (Q₁ Q₂ Q₃ : Type v) [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃]
        [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q₃]
        [IsTopologicalGroup Q₁] [IsTopologicalGroup Q₂] [IsTopologicalGroup Q₃]
        (R : DescentDiagram Q₁ Q₂ Q₃) (A G : Type v) [CommGroup A] [Group G]
        (p : A →* Q₁) (q : G →* Q₂) (pair : D.H0 → A →* ℂˣ)
        (ω₁ : Q₁ →ₜ* ℂˣ) (ω₂ : Q₂ →ₜ* ℂˣ) (ω : G →* ℂˣ)
        (i : R.I →* A) (i' : R.I →* G) (k : R.J →* A) (k' : R.K → G),
        (∀ x, ω₁ (p x) = pair (D.classOf t) x) → (∀ y, ω₂ (q y) = ω y) →
        (∀ r, p (i r) = R.l12 r) → (∀ r, q (i' r) = R.r12 r) →
        (∀ r, p (k r) = R.l13 r) → (∀ r, q (k' r) = R.l23 r) →
        (∀ r, ω (i' r) = pair (D.classOf z) (i r)) →
        (∀ r, pair (D.classOf z) (k r) = 1) → (∀ r, ω (k' r) = 1) →
        (∀ x, ω₁ (p x) = pair (D.classOf z) x) ∧ R.Compatible ω₁ ω₂ 1 ∧
        ∃! η : R.Infinity →ₜ* ℂˣ, ∀ x, η (R.project x) = ω₁ x.1 * ω₂ x.2.1

end Langlands.Stabilization.Descent
