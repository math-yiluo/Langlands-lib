import Langlands.Stabilization.Geometric.DistributionBasis

/-! # Transfer and its inverse on the full geometric bases -/

open Langlands.Global

universe u

namespace Langlands.Stabilization.Geometric

/-- Expansions of test evaluations and both adjoint identities in (5.3)–(5.5).
Each row is confined to the semisimple part of its index. -/
def TransferRowsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T),
    (∀ δ γ, γ ∈ (D.transfer δ).support → γ.1 = δ.1) ∧
    (∀ γ δ, δ ∈ (D.inverse γ).support → δ.1 = γ.1) ∧
    (∀ δ (f : T.space), D.endoscopic δ f =
      ∑ γ ∈ (D.transfer δ).support, D.transfer δ γ * D.invariant γ f) ∧
    (∀ γ (f : T.space), D.invariant γ f =
      ∑ δ ∈ (D.inverse γ).support, D.inverse γ δ * D.endoscopic δ f) ∧
    (∀ γ γ', (∑ δ ∈ (D.inverse γ).support, D.inverse γ δ * D.transfer δ γ') =
      Finsupp.single γ (1 : ℂ) γ') ∧
    (∀ δ δ', (∑ γ ∈ (D.transfer δ).support, D.transfer δ γ * D.inverse γ δ') =
      Finsupp.single δ (1 : ℂ) δ')

end Langlands.Stabilization.Geometric
