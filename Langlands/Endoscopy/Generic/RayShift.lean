import Langlands.Endoscopy.Tempered.RegularRayStatement

/-! # Moving a fixed ray dilation from a group chart to its orbital row -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered
universe f g x

/-- An inverse shift on the test cancels the extra factor in the chart
scale and realizes the same shift on the orbital row. -/
def RayShiftStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [TopologicalSpace X] [IsModuleTopology F X] [MulAction G X]
    (A : OrbitRow μ X) (d r : ℕ), Module.finrank F X = d + r →
    ∀ (s : Fˣ) (n : ℕ) (φ : SchwartzBruhat X),
      let φ' := regularDilation d (s ^ n)⁻¹ φ
      let q := fun t : Fˣ => ((dilationRadius t ^ 2) ^ r)⁻¹
      ∀ t : Fˣ, regularDilation d (t * s ^ n) φ' = regularDilation d t φ ∧
        q (t * s ^ n) * A.value φ' = q t * A.ray d s n φ

end Langlands.Endoscopy.Generic
