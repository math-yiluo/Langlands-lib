import Langlands.Stabilization.Geometric.Descent.RawProjection
import Langlands.Stabilization.Geometric.UnipotentIntegralProjection

/-! # Central projection of the raw invariant on unipotent labels -/

open Filter Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

attribute [local instance] GeometricTests.partTopology

/-- A criterion for the projection of a raw invariant at a unipotent label,
and uniqueness of the coefficients in any complete list of measured lifts. -/
def UnipotentRawProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {S : Finset (Place F)} (K : ∀ i, Levels (G.component i).G),
    (∀ w : InfinitePlace F, Sum.inl w ∈ S) →
    (∀ i, HyperspecialOutside S (K i)) →
    (∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v) →
    (∀ v : FinitePlace F, Sum.inr v ∉ S →
      (G.rationalUnipotentLabels {Sum.inr v}).Finite) →
    ∀ {Q : GlobalKGroup F} (q : GlobalCentralExtension G Q)
      {χ : q.globalKernel.Character} {T : GeometricTests χ S} (D : DistributionBasis χ S T)
      (a : RawInvariant χ S) (C : CoefficientFamilies.{u,v,w,r} D),
      (∀ e ∈ D.Γunip, a.Projection C e K ↔
        (e ∈ D.Γell → ∃ p : RationalOrbit χ S, D.orbital p.orbitalClass = e ∧
          ∃ m r, p.HasOrbitalRatio D m r) ∧
        (e ∉ D.Γell → C.aEll e = 0) ∧
        ∀ p : RationalOrbit χ S, D.orbital p.orbitalClass = e →
          ∀ m r, p.HasOrbitalRatio D m r → C.aEll e = a p m * (r : ℂ)) ∧
      (C.EllipticInputs → (∀ e ∈ D.ΓellUnip, D.admissibleΓ e → a.Projection C e K) →
        (∀ e ∈ D.Γunip, a.Projection C e K) ∧
        ∀ {B : Type t} [Fintype B] (P : D.UnipotentLifts B)
          (E : B ≃ ↥(G.rationalUnipotentLabels S)),
          (∀ x, (E x).val = (P.rep x).unipotentFactorClass) →
          ∀ b : B → ℂ, (∀ e ∈ D.Γunip, P.ProjectsAt C b e) ↔
            ∀ x, b x = a (P.rep x) (P.measure x))

end Langlands.Stabilization.Geometric
