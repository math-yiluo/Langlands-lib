import Langlands.Endoscopy.Generic.NormalizedPatch
import Langlands.Endoscopy.Tempered.FrameMassStatement

/-! # The frame mass determined by a normalized nilpotent patch -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open MulAction NormedSpace MeasureTheory Filter Tempered HarmonicAnalysis
universe g u

/-- The regular normalization on shrinking patches determines the stabilizer
mass for every frame of the infinitesimal centralizer. -/
def PatchFrameMassStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {A : Type u} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y] [MulAction G Y]
    [MeasurableSpace Y] [BorelSpace Y] {B : Type} [NormedAddCommGroup B] [NormedSpace F B]
    [FiniteDimensional F B] [MeasurableSpace B] [BorelSpace B]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (N : OrbitTerm μ Y) (d : Y →ₗ[F] Y) (L P : AddSubgroup Y) (t : ℕ → Fˣ)
    (dy : Measure Y) [dy.IsAddHaarMeasure] (db : Measure B) [db.IsAddHaarMeasure]
    (C : B →L[F] Y) (r : ℂ),
    let x := N.x
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 →
    (∀ z ∈ e.source, ρ (e z) = exp (i z)) → IsNilpotent (i x) →
    (∀ g : G, i (g • x) = ρ g * i x * ρ g⁻¹) →
    (∀ z, i (d z) = i x * i z - i z * i x) →
    (∃ a : Y → G, a x = 1 ∧ ContinuousAt a x ∧
      ∀ᶠ y in 𝓝 x, y ∈ orbit G x → a y • x = y) →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) → IsOpen (P : Set Y) → IsCompact (P : Set Y) →
    (∀ s : Fˣ, ∀ m, d m ∈ scaledSubgroup P s ↔
      m ∈ scaledSubgroup L s ⊔ (LinearMap.ker d).toAddSubgroup) →
    Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    (∀ᶠ n in atTop, μ.real (e '' (scaledSubgroup L (t n) : Set Y)) =
      dy.real (scaledSubgroup L (t n) : Set Y)) →
    OrbitPatch G x N.integral (Module.finrank F (LinearMap.range d))
      (fun n => dilationRadius (t n)) (fun n => {z | z - x ∈ scaledSubgroup P (t n)}) →
    Function.Injective C → C.range = LinearMap.ker d → N.FrameMass e C db r →
    r = (dy.real (L : Set Y) : ℂ) / (db.real (C ⁻¹' (L : Set Y)) : ℂ)

end Langlands.Endoscopy.Generic
