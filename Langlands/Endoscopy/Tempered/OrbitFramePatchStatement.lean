import Langlands.Endoscopy.Generic.FramedPatch
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport

/-! # Whittaker cells for a frame-normalized orbit -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Tempered
open MulAction NormedSpace MeasureTheory Filter HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe g u

set_option maxHeartbeats 1200000 in
/-- An orbit integral normalized by its frame mass on one self-dual lattice
has unit patches on every such lattice after dividing by the group chart factor. -/
def OrbitFramePatchStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {A : Type u} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [IsModuleTopology F Y] [MulAction G Y] [ContinuousSMul G Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
    [MeasurableSpace E] [BorelSpace E] (db : Measure E) [db.IsAddHaarMeasure]
    (ψ : UnitaryAdditiveCharacter F) {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G) (v : ℝ≥0)
    (N : OrbitTerm μ Y) (d : Y →ₗ[F] Y) (C : E →L[F] Y) (M L : AddSubgroup Y) (t : ℕ → Fˣ),
    let dy := pairingSelfDualMeasure ψ β
    let x := N.x
    let P := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator (L : Set Y)
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 →
    (∀ z ∈ e.source, ρ (e z) = exp (i z)) → IsNilpotent (i x) →
    (∀ g : G, i (g • x) = ρ g * i x * ρ g⁻¹) →
    (∀ z, i (d z) = i x * i z - i z * i x) →
    (∃ a : Y → G, a x = 1 ∧ ContinuousAt a x ∧
      ∀ᶠ y in 𝓝 x, y ∈ orbit G x → a y • x = y) →
    v ≠ 0 → (∃ V ∈ 𝓝 (0 : Y), ∀ U ⊆ V, IsOpen U → IsCompact U →
      μ.real (e '' U) = (v : ℝ) * dy.real U) →
    (∀ y z, β z (d y) = -β (d z) y) → Function.Injective C → C.range = LinearMap.ker d →
    IsOpen (M : Set Y) → IsCompact (M : Set Y) →
    (∀ y, (∀ z ∈ M, ψ.complex (β z (d y)) = 1) ↔
      y ∈ M ⊔ (LinearMap.ker d).toAddSubgroup) →
    N.FrameMass e C db ((dy.real (M : Set Y) : ℂ) / (db.real (C ⁻¹' (M : Set Y)) : ℂ)) →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    (∀ y, (∀ z ∈ L, ψ.complex (β z (d y)) = 1) ↔
      y ∈ L ⊔ (LinearMap.ker d).toAddSubgroup) →
    Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    OrbitPatch G x ((v : ℂ)⁻¹ • N.integral) (Module.finrank F (LinearMap.range d))
      (fun n => dilationRadius (t n)) (fun n => {z | z - x ∈ scaledSubgroup P (t n)})

end Langlands.Endoscopy.Tempered
