import Langlands.Endoscopy.Cover.RealKernel

/-! # The E-group of a real torus and the twisted L-group -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Representation NormalizedTwoCocycle.Extension

universe u v

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  (c : RealConjugation Γ) (ρ : Representation ℤ Γ M)

/-- The type, viewed on the whole lattice by pullback from the real kernel. -/
def realType {n : ℕ} (a : RealKernel ρ →* rootsOfUnity n ℂ) : AnalyticDual ρ :=
  (AnalyticDual.character ρ).symm (((rootsOfUnity n ℂ).subtype.comp a).comp
    (Coinvariants.mk ρ).toAddMonoidHom.toMultiplicative)

/-- The exact sequence and distinguished lift of Adams–Vogan, Definition 5.9.
The quotient of order two records the two cosets of the dual torus. -/
structure IsRealEGroup (z : AnalyticDual ρ) {E : Type v} [Group E] [TopologicalSpace E]
    (i : AnalyticDual ρ →* E) (p : E →* Γ) (δ : E) : Prop where
  exactSeq : TopologicalGroup.IsSES i p
  lift : p δ = c.σ
  action : ∀ a, δ * i a * δ⁻¹ = i (c.σ • a)
  square : δ ^ 2 = i z

/-- The E-group part of Kaletha, Proposition 2.9.3. The isomorphism respects
both ends of the exact sequence and the distinguished lift. -/
def RealEGroupStatement : Prop :=
  ∀ {Δ A : Type u} [Group Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] [AddCommGroup A]
    (d : RealConjugation Δ) (α : Representation ℤ Δ A) (n : ℕ) [NeZero n]
    (χ : PontryaginDual (TwoCocycle α) →ₜ* rootsOfUnity n ℂ) (t : TwoCocycle α),
    Represents α χ t →
    let z := realType α (realRestriction d α n χ)
    z = lCocycle t (d.σ,d.σ) ∧ d.σ • z = z ∧
    IsTopologicalGroup (TorusLGroup t) ∧
    IsRealEGroup d α z (inl (lCocycle t)) (projection (lCocycle t))
      (sectionMap (lCocycle t) d.σ) ∧
    ∀ {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (i : AnalyticDual α →* E) (p : E →* Δ) (δ : E), IsRealEGroup d α z i p δ →
      ∃! e : TorusLGroup t ≃ₜ* E, (∀ a, e (inl (lCocycle t) a) = i a) ∧
        (∀ x, p (e x) = projection (lCocycle t) x) ∧ e (sectionMap (lCocycle t) d.σ) = δ

end Langlands.Endoscopy.Cover
