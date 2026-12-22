import Langlands.Endoscopy.Generic.ExponentialVolumes
import Langlands.Endoscopy.Generic.QuotientOrbits
import Langlands.Endoscopy.Tempered.FrameMassStatement

/-! # Common normalization for orbit patches and centralizer coordinates -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open MulAction NormedSpace MeasureTheory Filter Tempered HarmonicAnalysis
universe g u

/-- The same quotient measure gives a unit patch and a stabilizer mass
in prescribed linear coordinates. The factor is a ratio of lattice volumes. -/
def FramedPatchStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {A : Type u} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y] [MulAction G Y]
    [MeasurableSpace Y] [BorelSpace Y] (dY : Measure Y) [dY.IsAddHaarMeasure]
    {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
    [MeasurableSpace E] [BorelSpace E] (db : Measure E) [db.IsAddHaarMeasure]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (x : Y) (d : Y →ₗ[F] Y) (L : AddSubgroup Y) (R : Distribution Y) (C : E →L[F] Y) (w : ℂ),
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 →
    (∀ z ∈ e.source, ρ (e z) = exp (i z)) → IsNilpotent (i x) →
    (∀ g : G, i (g • x) = ρ g * i x * ρ g⁻¹) →
    (∀ z, i (d z) = i x * i z - i z * i x) →
    (∃ a : Y → G, a x = 1 ∧ ContinuousAt a x ∧
      ∀ᶠ y in 𝓝 x, y ∈ orbit G x → a y • x = y) →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) → QuotientOrbital μ x R →
    Function.Injective C → C.range = LinearMap.ker d →
    (∃ V ∈ 𝓝 (0 : Y), ∀ U ⊆ V, IsOpen U → IsCompact U → μ.real (e '' U) = dY.real U) →
    let q := (dY.real (L : Set Y) : ℂ) / (db.real (C ⁻¹' (L : Set Y)) : ℂ)
    q ≠ 0 ∧ ∃ (r : ℝ≥0) (T : OrbitTerm μ Y), 0 < r ∧ T.x = x ∧ T.weight = w ∧
      T.integral = (r : ℂ) • R ∧ QuotientOrbital μ x T.integral ∧ T.FrameMass e C db q ∧
      ∀ (B : AddSubgroup Y) (t : ℕ → Fˣ), IsOpen (B : Set Y) → IsCompact (B : Set Y) →
      (∀ s : Fˣ, ∀ m, d m ∈ scaledSubgroup B s ↔
        m ∈ scaledSubgroup L s ⊔ (LinearMap.ker d).toAddSubgroup) →
      Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
      OrbitPatch G x T.integral (Module.finrank F (LinearMap.range d))
        (fun n => dilationRadius (t n)) (fun n => {z | z - x ∈ scaledSubgroup B (t n)})

end Langlands.Endoscopy.Generic
