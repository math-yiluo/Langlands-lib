import Langlands.Stabilization.Descent.OrdinaryParameters
import Langlands.Stabilization.Descent.UnitaryChart

/-! # Ordinary parameters at the rational unitary identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic UnitaryOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The elliptic rational identity in the degree-four unitary chart. -/
def unitaryPoint (C : UnitaryOrbit.Chart) : MW.Semisimple C.θ := ⟨1, C.ss⟩

/-- The prescribed change of basis yields a unique positive parameter in
any frame containing its endpoint. The modified action is represented by
the scalar translate of the diagonal matrix even though the endpoint is
outside the special locus. -/
def UnitaryParametersStatement : Prop :=
  ∀ C : UnitaryOrbit.Chart,
    (∃ x, C.m x = g C.a) ∧
    ∀ x : Geom C.L.group, C.m x = g C.a →
      C.m (C.q x) = d ∧ ¬ C.D.IsSpecialPoint (C.q x) ∧
      ∀ A : MW.Frame C.L, C.q x ∈ A.T.incl.range →
        (∃! p : MW.Parameter A C.D, Readout (unitaryPoint C) x p) ∧
        ∀ p : MW.Parameter A C.D, Readout (unitaryPoint C) x p →
          chiOrd C.hG A C.D (MW.cls C.hG (unitaryPoint C)) =
            Quotient.mk (MW.conjugacy A C.D) p ∧
          BasedAction p (C.q x) ∧
          ∀ σ : Gal ℚ,
            A.T.Represents (C.D.z σ * C.q x) (p.val.action σ p.val.mu) ∧
            C.m (C.D.z σ * C.q x) = shift C.a σ • d

end Langlands.Stabilization.Descent.PrenormParameters
