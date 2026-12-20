import Langlands.Endoscopy.Generic.OrbitScaling
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Orbit moduli in symplectic and orthogonal Lie algebras -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped _root_.Matrix

/-- Any matrix group between the special and full isometry groups, acting
by conjugation on the skew matrices, has the commutator rank as exponent
in the relative Haar modulus for every nilpotent orbit. -/
def MatrixModulusStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Matrix ι ι F) (G : Subgroup (Matrix ι ι F)ˣ) (V : Submodule F (Matrix ι ι F))
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G V],
    IsUnit b → (bᵀ = b ∨ bᵀ = -b) →
    (∀ g ∈ G, g.valᵀ * b * g.val = b) →
    (∀ g : (Matrix ι ι F)ˣ, g.valᵀ * b * g.val = b → g.val.det = 1 → g ∈ G) →
    (∀ y, y ∈ V ↔ yᵀ * b + b * y = 0) →
    (∀ (g : G) (y : V), (g • y).val = g.val.val * y.val * (g.val⁻¹).val) →
    ∀ x : V, IsNilpotent x.val →
      OrbitModulus F G x (Module.finrank F (LinearMap.range
        ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp V.subtype)))

end Langlands.Endoscopy.Generic
