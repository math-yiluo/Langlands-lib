import Langlands.Endoscopy.Generic.StabilizerExponential
import Langlands.Endoscopy.Tempered.OrbitCellStatement

/-! # Normalized small exponential subgroups and their stabilizer intersections -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open MulAction NormedSpace MeasureTheory Filter Tempered HarmonicAnalysis
universe g u

/-- Group and stabilizer Haar measures can be scaled once for all shrinking
lattices. Their volume exponents are the ambient and kernel dimensions. -/
def ExponentialVolumesStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {A : Type u} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y] [MulAction G Y]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (x : Y) (d : Y →ₗ[F] Y) (L : AddSubgroup Y),
    let H := stabilizer G x
    ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 →
    (∀ z ∈ e.source, ρ (e z) = exp (i z)) → IsNilpotent (i x) →
    (∀ g : G, i (g • x) = ρ g * i x * ρ g⁻¹) →
    (∀ z, i (d z) = i x * i z - i z * i x) → IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
      ∀ t : ℕ → Fˣ, Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
      ∀ᶠ n in atTop, ∃ K : Subgroup G, (K : Set G) = e '' (scaledSubgroup L (t n) : Set Y) ∧
        IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
        ((a • μ).real (K : Set G) : ℂ) = dilationRadius (t n) ^ Module.finrank F Y ∧
        ((b • ν).real {h : H | h.val ∈ K} : ℂ) =
          dilationRadius (t n) ^ Module.finrank F (LinearMap.ker d)

end Langlands.Endoscopy.Generic
