import Langlands.Endoscopy.Tempered.StabilizerFrameStatement

/-! # Transporting a regular centralizer to an incident orbit -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open NormedSpace MeasureTheory HarmonicAnalysis

universe f g y b v

/-- When a regular point lies in the closure of dilated conjugates, a
covariant frame valid near that point gives the full centralizer back on
the original orbit, with regular dimension and positive stabilizer mass. -/
def IncidentFrameStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y] [MulAction G Y]
    {R : Type v} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R]
    {B : Type b} [NormedAddCommGroup B] [NormedSpace F B] [FiniteDimensional F B]
    [IsUltrametricDist B] [MeasurableSpace B] [BorelSpace B]
    (db : Measure B) [db.IsAddHaarMeasure] (T : OrbitTerm μ Y) (i : Y →L[F] R) (ρ : G →* R)
    (e : OpenPartialHomeomorph Y G) (C : Y → B →L[F] Y) (x : Y)
    (u : ℕ → Fˣ) (L : ℕ → B ≃ₗ[F] B),
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, ρ (e z) = exp (i z)) →
    (∀ (g : G) z, i (g • z) = ρ g * i z * ρ g⁻¹) →
    Function.Injective (C x) → ContinuousAt C x →
    (∀ᶠ w in 𝓝 x, ∀ z, Commute (i z) (i w) ↔ z ∈ (C w).range) →
    (∀ n (g : G) b, g • C (u n • (g⁻¹ • T.x)) b = C T.x (L n b)) →
    x ∈ closure (Set.range (fun p : ℕ × G => u p.1 • (p.2⁻¹ • T.x))) →
    Function.Injective (C T.x) ∧ (∀ z, Commute (i z) (i T.x) ↔ z ∈ (C T.x).range) ∧
    (∀ d : Y →ₗ[F] Y, (∀ z, i (d z) = i T.x * i z - i z * i T.x) →
      Module.finrank F (Y ⧸ LinearMap.ker d) + Module.finrank F B = Module.finrank F Y) ∧
    ∃ a : ℝ, 0 < a ∧ T.FrameMass e (C T.x) db (a : ℂ) ∧
      ∀ A : B ≃ₗ[F] B, T.FrameMass e (C T.x ∘ A) db ((a : ℂ) * dilationRadius (LinearEquiv.det A))

end Langlands.Endoscopy.Tempered
