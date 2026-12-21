import Langlands.Endoscopy.Generic.RadicalModulus
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Unimodularity from a chart on a radical -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure Filter
universe g

/-- A conjugation on a local Haar chart of an alternating radical has
trivial modulus if its linear model extends to a simultaneous isometry
of the alternating form and a nondegenerate pairing. -/
def RadicalUnimodularStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (β B : LinearMap.BilinForm F V) (T : V ≃ₗ[F] V) (e : LinearMap.ker B → G) (u : G),
    β.Nondegenerate → B.IsAlt → (∀ y z, β (T y) (T z) = β y z) →
    (∀ y z, B (T y) (T z) = B y z) → LocalHaarChart e →
    (∀ᶠ y in 𝓝 0, ∀ z : LinearMap.ker B, z.val = T y.val → e z = u * e y * u⁻¹) →
      modularCharacter u = 1

end Langlands.Endoscopy.Generic
