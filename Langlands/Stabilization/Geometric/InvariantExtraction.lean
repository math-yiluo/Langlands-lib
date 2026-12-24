import Langlands.Stabilization.Geometric.HeckeGeometricCriteria
import Langlands.Stabilization.Geometric.OrbitalSeparation

/-! # Recovering the invariant input from the geometric forms of §2 -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
  {T : GeometricTests ζ V} (D : DistributionBasis ζ V T)

namespace DistributionBasis

/-- Discrete support of a §2 expansion, restricted in the elliptic range
to admissible indices of the global elliptic set. -/
def InvariantSupport (k : GeometricRange) (E : Set D.Γ) : Prop :=
  T.DiscreteIndices E ∧ (k = elliptic → ∀ γ ∈ E, γ ∈ D.Γell ∧ D.admissibleΓ γ)

/-- The expansion of a given invariant form, with scalar coefficients
extended by zero to the whole invariant basis. -/
def InvariantSeries (k : GeometricRange) (I : ↥(k.tests T) →ₗ[ℂ] ℂ) (a : D.Γ → ℂ) : Prop :=
  D.InvariantSupport k (Function.support a) ∧
    ∀ f : ↥(k.tests T), I f = ∑ᶠ γ, a γ * D.invariant γ f.val

/-- The invariant input in the coordinates used by `CoefficientSystem`.
The last clause identifies the coefficients of every such expansion. -/
def Recovers (k : GeometricRange) (I : ↥(k.tests T) →ₗ[ℂ] ℂ)
    (q : ∀ p, D.gamma p →₀ ℂ) : Prop :=
  T.LocallyFinite {p | q p ≠ 0} ∧
  D.InvariantSeries k I (fun γ => q γ.1 γ.2) ∧
  (∀ f : ↥(k.tests T), I f = D.blockSum (fun p => (D.A p).repr.symm (q p)) f.val) ∧
  ∀ a, D.InvariantSeries k I a → ∀ γ : D.Γ, q γ.1 γ.2 = a γ

end DistributionBasis

/-- Extraction on the actual test submodule of each range. Only the
elliptic assertion needs the hypothesis about a finite place. -/
def InvariantExtractionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T) (k : GeometricRange),
    D.NormalizedTests → (k = orbital ∨ (T.IsHecke ∧ ∃ v : FinitePlace F, Sum.inr v ∈ V)) →
    (∀ E, D.InvariantSupport k E → ∀ γ ∈ E, ∃ f : ↥(k.tests T),
      ∀ μ ∈ E, D.invariant μ f.val = if μ = γ then 1 else 0) ∧
    ∀ I : ↥(k.tests T) →ₗ[ℂ] ℂ, (∃ a, D.InvariantSeries k I a) →
      ∃! q, D.Recovers k I q

end Langlands.Stabilization.Geometric
