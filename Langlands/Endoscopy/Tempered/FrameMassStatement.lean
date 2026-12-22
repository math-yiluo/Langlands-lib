import Langlands.Endoscopy.Tempered.SectionSlicesStatement
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Stabilizer volumes in moving linear coordinates -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter QuotientIntegration MulAction

universe f g y b

/-- Local Haar normalization on the stabilizer in the coordinates `e ∘ C`. -/
def OrbitTerm.FrameMass {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [TopologicalSpace Y] [MulAction G Y] (T : OrbitTerm μ Y)
    {B : Type b} [Zero B] [TopologicalSpace B] [MeasurableSpace B]
    (e : Y → G) (C : B → Y) (db : Measure B) (r : ℂ) : Prop :=
  letI := T.space
  letI := T.borel
  let H := stabilizer G T.x
  ∃ (_ : MeasurableSpace H) (_ : BorelSpace H) (_ : MeasurableMul H)
    (dh : Measure H) (_ : dh.IsHaarMeasure) (_ : dh.IsMulRightInvariant),
      IsCompatible H μ dh T.ν ∧ ∃ W ∈ 𝓝 (0 : B), ∀ S ⊆ W, IsOpen S → IsCompact S →
        (dh.real {h : H | (h : G) ∈ (e ∘ C) '' S} : ℂ) = r * (db.real S : ℂ)

/-- The determinant of the change of coordinates from the moving frame to
the original one gives the change of stabilizer intersection mass. -/
def FrameMassStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [CompleteSpace Y] [MulAction G Y] [SMulCommClass G F Y]
    {B : Type b} [NormedAddCommGroup B] [NormedSpace F B] [FiniteDimensional F B]
    [MeasurableSpace B] [BorelSpace B] (db : Measure B) [db.IsAddHaarMeasure]
    (N T : OrbitTerm μ Y) (e : OpenPartialHomeomorph Y G) (C : Y → B →L[F] Y)
    (s : Fˣ) (d : ℕ) (g : ℕ → G) (L : ℕ → B ≃ₗ[F] B) (a r : ℂ),
    let y := fun n => (s ^ 2) ^ n • ((g n)⁻¹ • T.x)
    0 ∈ e.source → e 0 = 1 →
    (∀ (u : G) z, z ∈ e.source → u • z ∈ e.source → e (u • z) = u * e z * u⁻¹) →
    (∀ᶠ w in 𝓝 N.x, ∀ z ∈ e.source, e z • w = w ↔ z ∈ (C w).range) →
    Function.Injective (C N.x) → ContinuousAt C N.x → Tendsto y atTop (𝓝 N.x) →
    (∀ᶠ n in atTop, ∀ b, g n • C (y n) b = C T.x (L n b)) →
    (∀ V ∈ 𝓝 (0 : B), ∃ W ∈ 𝓝 (0 : B), ∀ᶠ n in atTop, L n '' W ⊆ V) →
    (∀ n, LinearEquiv.det (L n) = (s ^ d) ^ n) →
    r ≠ 0 → N.FrameMass e (C N.x) db r → T.FrameMass e (C T.x) db (a * r) →
    ∃ (K : Subgroup G) (c : ℂ), IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧
      c ≠ 0 ∧ N.IntersectionMass K 1 c ∧
      ∀ᶠ n in atTop, T.IntersectionMass K (g n) (a * (dilationRadius s ^ d) ^ n * c)

end Langlands.Endoscopy.Tempered
