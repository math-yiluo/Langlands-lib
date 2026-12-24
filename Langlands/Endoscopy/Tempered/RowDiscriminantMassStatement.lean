import Langlands.Endoscopy.Tempered.DiscriminantMassStatement

/-! # Common masses for a row of regular orbits in a trace algebra -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Module Weighted HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LinearMap (BilinForm)

universe f g y b u r o

/-- With the self-dual trace measure on the ambient space, the weights of a
row can be written using one coordinate measure for all centralizers. -/
def RowDiscriminantMassStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    {B : Type b} [NormedAddCommGroup B] [NormedSpace F B] [FiniteDimensional F B]
    [MeasurableSpace B] [BorelSpace B] {I : Type u} [Fintype I] [DecidableEq I]
    {R : Type r} [Ring R] [Algebra F R] (ι : Y →ₗ[F] R) (ρ : G →* R) (t : R →ₗ[F] F)
    (ψ : UnitaryAdditiveCharacter F) (β : BilinForm F Y) (d : Y → Y →ₗ[F] Y)
    (C : Y → B →L[F] Y) (b : Basis I F B) (k : I → ℕ) (db : Measure B) [db.IsAddHaarMeasure]
    (dy : Measure Y) (e : Y → G) (s : Fˣ) {O : Type o} (A : OrbitRow μ Y)
    (N : O → OrbitTerm μ Y) (L : O → AddSubgroup Y) (v δ : Fin A.count → ℂ) (Δ : O → ℂ),
    let X := fun j => (A.term j).x
    let x := fun r => (N r).x
    let γ := fun j => β.comp (C (X j)).toLinearMap (C (X j)).toLinearMap
    let w := fun j (p : ℕ × G) => (s ^ 2) ^ p.1 • (p.2⁻¹ • X j)
    let q := fun r => (dy.real (L r : Set Y) : ℂ) / (db.real ((C (x r)) ⁻¹' (L r : Set Y)) : ℂ)
    Function.Injective ι → (∀ z u, t (z * u) = t (u * z)) →
    (∀ g : G, ∀ y, ι (g • y) = ρ g * ι y * ρ g⁻¹) →
    (∀ y z, ι (d y z) = ι y * ι z - ι z * ι y) →
    (∀ y z, β y z = t (ι y * ι z)) → β.Nondegenerate → dy = pairingSelfDualMeasure ψ β →
    Continuous C →
    (∀ j (p : ℕ × G) i, C (w j p) (b i) = (((s ^ 2) ^ p.1 : Fˣ) : F) ^ k i •
      (p.2⁻¹ • C (X j) (b i))) →
    (∀ j, Function.Injective (C (X j)) ∧ ∀ z, Commute (ι z) (ι (X j)) ↔ z ∈ (C (X j)).range) →
    (∀ j, finrank F (Y ⧸ LinearMap.ker (d (X j))) = ∑ i, 2 * k i) →
    (∀ j, detModuloKernel (d (X j)) ≠ 0) →
    (∀ j, (A.term j).FrameMass e (C (X j)) (pairingSelfDualMeasure ψ (γ j)) (v j)) →
    (∀ r, Function.Injective (C (x r)) ∧
      ∀ᶠ y in 𝓝 (x r), ∀ z, Commute (ι z) (ι y) ↔ z ∈ (C y).range) →
    (∀ r, IsOpen (L r : Set Y) ∧ IsCompact (L r : Set Y)) →
    (∀ r y, (∀ z ∈ L r, ψ.complex (β z (d (x r) y)) = 1) ↔
      y ∈ L r ⊔ (LinearMap.ker (d (x r))).toAddSubgroup) →
    (∀ j, (A.term j).weight = δ j * (v j * (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (detModuloKernel (d (X j)))) : ℂ))) →
    (∀ r j, x r ∈ closure (Set.range (w j)) → δ j = Δ r) →
    ∃ a : Fin A.count → ℂ,
      (∀ j, (A.term j).FrameMass e (C (X j)) db (a j)) ∧
      ∀ r j, x r ∈ closure (Set.range (w j)) → (A.term j).weight = Δ r * (a j / q r)

end Langlands.Endoscopy.Tempered
