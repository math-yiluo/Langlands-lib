import Langlands.Endoscopy.Tempered.IncidentWeightStatement
import Langlands.Endoscopy.Tempered.FrameMassStatement

/-! # Common frame measures and the incident mass ratio -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Module Weighted HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LinearMap (BilinForm)

universe f g y b u

/-- A single mass coefficient in fixed coordinates works simultaneously at
all limits of the orbit along the square ray. -/
def DiscriminantMassStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    {B : Type b} [NormedAddCommGroup B] [NormedSpace F B] [FiniteDimensional F B]
    [MeasurableSpace B] [BorelSpace B] {I : Type u} [Fintype I] [DecidableEq I]
    (ψ : UnitaryAdditiveCharacter F) (β : BilinForm F Y) (d : Y → Y →ₗ[F] Y)
    (C : Y → B →L[F] Y) (b : Basis I F B) (k : I → ℕ) (db : Measure B) [db.IsAddHaarMeasure]
    (T : OrbitTerm μ Y) (e : Y → G) (s : Fˣ) (v : ℂ),
    let X := T.x
    let γ := β.comp (C X).toLinearMap (C X).toLinearMap
    let c := fun w i => C w (b i)
    let u := fun n : ℕ => (s ^ 2) ^ n
    let w := fun p : ℕ × G => u p.1 • (p.2⁻¹ • X)
    β.IsSymm → β.Nondegenerate → (∀ g : G, ∀ y z, β (g • y) (g • z) = β y z) →
    (∀ y z t, β z (d y t) = -β (d y z) t) → (∀ z, Continuous (fun y => d y z)) →
    Continuous C → (∀ p z, d (w p) (p.2⁻¹ • z) = (u p.1 : F) • (p.2⁻¹ • d X z)) →
    (∀ p i, c (w p) i = (u p.1 : F) ^ k i • (p.2⁻¹ • c X i)) →
    finrank F (Y ⧸ LinearMap.ker (d X)) = ∑ i, 2 * k i → detModuloKernel (d X) ≠ 0 →
    γ.Nondegenerate → T.FrameMass e (C X) (pairingSelfDualMeasure ψ γ) v →
    ∃ a : ℂ, T.FrameMass e (C X) db a ∧ ∀ (x : Y) (L : AddSubgroup Y),
      x ∈ closure (Set.range w) → Function.Injective (C x) →
      (∀ᶠ y in 𝓝 x, (C y).range = LinearMap.ker (d y)) →
      IsOpen (L : Set Y) → IsCompact (L : Set Y) →
      (∀ y, (∀ z ∈ L, ψ.complex (β z (d x y)) = 1) ↔ ∃ t, y - C x t ∈ L) →
      let q := ((pairingSelfDualMeasure ψ β).real (L : Set Y) : ℂ) /
        (db.real ((C x) ⁻¹' (L : Set Y)) : ℂ)
      q ≠ 0 ∧ a / q = v * (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (detModuloKernel (d X))) : ℂ)

end Langlands.Endoscopy.Tempered
