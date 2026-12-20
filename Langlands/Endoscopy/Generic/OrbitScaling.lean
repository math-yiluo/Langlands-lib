import Langlands.Endoscopy.Generic.QuotientOrbits
import Langlands.Analysis.Local.QuotientAutomorphismStatement

/-! # Homogeneity from the Haar modulus of a stabilizer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered MulAction QuotientIntegration
universe g

/-- A conjugator taking the orbit representative to its square multiple,
with the Haar modulus of its restriction to the stabilizer relative to the
ambient modulus. -/
def OrbitModulus (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {Y : Type} [AddCommGroup Y] [Module F Y] [MulAction G Y] (x : Y) (d : ℕ) : Prop :=
  let S := stabilizer G x
  ∀ t : Fˣ, ∃ (u : G) (α : G ≃ₜ* G), u • x = t ^ 2 • x ∧
    (∀ g, α g = u * g * u⁻¹) ∧
    ∃ h : ∀ g, α g ∈ S ↔ g ∈ S, ∀ [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S],
      mulEquivHaarChar (subgroupAutomorphism S α h) / mulEquivHaarChar α =
        distribHaarChar F t ^ d

/-- The modulus criterion gives the square homogeneity required by the
character expansion, for the original quotient orbital distribution. -/
def OrbitScalingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MulAction G Y] [ContinuousSMul G Y]
    [SMulCommClass G F Y] (x : Y) (D : Distribution Y) (d : ℕ),
    QuotientOrbital μ x D → OrbitModulus F G x d → SquareHomogeneous F D d

end Langlands.Endoscopy.Generic
