import Langlands.Stabilization.Geometric.UnipotentLabelEquivalence
import Langlands.Stabilization.Geometric.UnipotentCentralProjection
import Langlands.Stabilization.Geometric.Descent.IntegralLevels

/-! # Projection on the rational unipotent classes at integral levels -/

open Filter Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

/-- The outside test for rational unipotents, and the projection formula
when the raw coefficients are indexed by all rational unipotent labels.
Finiteness at a single place concerns only the rationally represented classes. -/
def UnipotentIntegralProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {S : Finset (Place F)} (K : ∀ i, Levels (G.component i).G),
    (∀ w : InfinitePlace F, Sum.inl w ∈ S) →
    (∀ i, HyperspecialOutside S (K i)) →
    (∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v) →
    (∀ v : FinitePlace F, Sum.inr v ∉ S →
      (G.rationalUnipotentLabels {Sum.inr v}).Finite) →
    (∀ (i : G.Index) (x : (G.component i).points), (G.component i).Unipotent x →
      ∃ g, ConjugatesOutside S (K i) x g) ∧
    ∀ {Q : GlobalKGroup F} (q : GlobalCentralExtension G Q)
      {χ : q.globalKernel.Character} {T : GeometricTests χ S} (D : DistributionBasis χ S T),
      (∀ a : RationalOrbit χ S, D.orbital a.orbitalClass ∈ D.Γunip →
        a.pair.Meets S (K a.i)) ∧
      ∀ e ∈ D.Γunip, ∀ Y : InvariantExpansion D e K,
        Subsingleton Y.I ∧ (Nonempty Y.I ↔ e ∈ D.Γell) ∧
        ∀ {B : Type t} [Fintype B] (P : D.UnipotentLifts B) (a : B → ℂ)
          (E : B ≃ ↥(G.rationalUnipotentLabels S)),
          (∀ b, (E b).val = (P.rep b).unipotentFactorClass) →
          (∀ j b, (Y.row j).rep.unipotentFactorClass = (P.rep b).unipotentFactorClass →
            (Y.row j).FromUnipotent K P a b) →
          ∀ C : CoefficientFamilies.{u,v,w,r} D, Y.Projects C →
            P.ProjectsAt C a e ∧
            ∀ b, D.orbital (P.rep b).orbitalClass = e → C.aEll e = a b * (P.ratio b : ℂ)

end Langlands.Stabilization.Geometric
