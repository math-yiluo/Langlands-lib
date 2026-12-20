import Langlands.Endoscopy.Generic.OrbitScaling
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! # Centralizer modulus from the alternating form of an orbit -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter MulAction
universe g

/-- The chart sends compact sets near zero to compact sets of the same
volume for some choice of Haar measures. -/
def LocalHaarChart {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type} [AddCommGroup V] [TopologicalSpace V] (e : V → G) : Prop :=
  letI := borel V
  letI := borel G
  ∃ (μ : Measure V) (_ : μ.IsAddHaarMeasure) (ν : Measure G) (_ : ν.IsHaarMeasure),
    ∃ U ∈ 𝓝 (0 : V), ∀ K ⊆ U, IsCompact K → IsCompact (e '' K) ∧ ν (e '' K) = μ K

/-- For the orbit of `x`, the infinitesimal stabilizer is the radical of
`ω x`. Use compatible local volume charts on the group and stabilizer. -/
def RadicalModulusStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [DistribMulAction G Y] [SMulCommClass G F Y]
    (ω : Y →ₗ[F] LinearMap.BilinForm F Y) (x : Y)
    (e : Y → G) (e' : LinearMap.ker (ω x) → stabilizer G x),
    (ω x).IsAlt → (∀ (u : G) a b c, ω (u • a) (u • b) (u • c) = ω a b c) →
    LocalHaarChart e → LocalHaarChart e' →
    (∀ᶠ y in 𝓝 (0 : LinearMap.ker (ω x)), (e' y : G) = e y) →
    (∀ t : Fˣ, ∃ u : G, u • x = t ^ 2 • x ∧
      ∀ᶠ y in 𝓝 (0 : Y), e (u • y) = u * e y * u⁻¹) →
    OrbitModulus F G x (Module.finrank F (Y ⧸ LinearMap.ker (ω x)))

end Langlands.Endoscopy.Generic
