import Langlands.Stabilization.Geometric.Descent.RawProjection
import Langlands.Stabilization.Geometric.UnipotentIntegralProjection
import Langlands.Stabilization.Geometric.RationalUnipotentRatio
import Langlands.Stabilization.Geometric.UnipotentMeasureCoordinates

/-! # Purely unipotent representatives for the raw elliptic expansion -/

open Filter Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

attribute [local instance] GeometricTests.partTopology

/-- Removing the semisimple part preserves the raw coefficient with its
quotient measure. For any finite indexing by rational labels one can choose
purely unipotent lifts giving a unique expansion of the elliptic vector. -/
def UnipotentRawLiftsStatement : Prop :=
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
      χ.TrivialOnBoundedOutside S → C.EllipticInputs →
      (∀ e ∈ D.ΓellUnip, D.admissibleΓ e → a.Projection C e K) →
      (∀ p : RationalOrbit χ S, D.orbital p.orbitalClass ∈ D.Γunip →
        ∀ m r, p.HasOrbitalRatio D m r →
          ∃ b : RationalOrbit χ S, b.s = 1 ∧
            (⟨b.i, b.x⟩ : Σ i, (G.component i).points) = ⟨p.i, p.s⁻¹ * p.x⟩ ∧
            b.orbitalClass = p.orbitalClass ∧
            ∃ n : OrbitalLift.QuotientMeasure b.heightPoint, HEq n.ν m.ν ∧
              b.HasOrbitalRatio D n r ∧ a b n = a p m) ∧
      ∀ {B : Type t} [Fintype B] (E : B ≃ ↥(G.rationalUnipotentLabels S)),
        ∃ P : D.UnipotentLifts B,
          (∀ x, (P.rep x).s = 1 ∧ (G.component (P.rep x).i).Unipotent (P.rep x).x ∧
            (E x).val = (P.rep x).unipotentFactorClass) ∧
          ∀ p : χ.Part S, χ.IsUnipotentPart S p → ∀ c : B → ℂ,
            (∀ f : T.space, (C.ellipticVector p).val f =
              ∑ x, c x * OrbitalLift.value (P.measure x) f) ↔
            ∀ x, c x = a (P.rep x) (P.measure x)

end Langlands.Stabilization.Geometric
