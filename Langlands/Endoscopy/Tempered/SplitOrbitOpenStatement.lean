import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement
import Langlands.HarmonicAnalysis.Distribution.TopologicalSupport

/-! # Local conjugacy at a cyclic nilpotent in split types B and C -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory HarmonicAnalysis QuotientIntegration MulAction ActionOrbital Filter

/-- At a nilpotent of maximal index the adjoint orbit admits a local section
continuous at the base point. Orbital integrals of all other nilpotents
have support disjoint from that point. -/
def SplitOrbitOpenStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : Family) (n : ℕ),
    let G := points b n F
    letI := adjointAction b n F
    letI := t2Space_of_finiteDimensional F F
    ∀ Y : lieSpace b n F, (∀ k : ℕ, Y.val ^ k = 0 ↔ size b n ≤ k) →
      (∃ a : lieSpace b n F → G, a Y = 1 ∧ ContinuousAt a Y ∧
        ∀ᶠ X in 𝓝 Y, IsNilpotent X.val → a X • Y = X) ∧
      ∀ Z : lieSpace b n F, IsNilpotent Z.val → Y ∉ orbit G Z →
        ∀ [MeasurableSpace (LeftQuotient (stabilizer G Z))]
          (ν : Measure (LeftQuotient (stabilizer G Z))) (D : Distribution (lieSpace b n F)),
          (∀ φ : SchwartzBruhat (lieSpace b n F), D φ = orbitalIntegral G Z ν φ) →
          Y ∉ D.support

end Langlands.Endoscopy.SplitBC
