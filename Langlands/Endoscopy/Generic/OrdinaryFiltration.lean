import Langlands.Endoscopy.Generic.ChartContraction
import Langlands.Endoscopy.Generic.ExponentialCoordinates
import Langlands.Endoscopy.Tempered.AdaptedLatticeStatement
import Langlands.Endoscopy.Tempered.WhittakerFiltrationStatement

/-! # Ordinary Whittaker lattices in an exponential chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered NormedSpace
open scoped Pointwise _root_.Topology
universe g w

/-- A polarization, the bounds along a cocharacter and the character in the
positive direction supply one lattice for the orbit patch and Whittaker test. -/
def OrdinaryFiltrationStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [IsModuleTopology F Y]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {A : Type w} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [IsUltrametricDist A]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (ψ : UnitaryAdditiveCharacter F) {β : LinearMap.BilinForm F Y}
    (hs : β.IsSymm) (hn : β.Nondegenerate)
    (x : Y) (b : Y →+ Y →+ Y) (d : Y →ₗ[F] Y) (q : Y →L[F] Y)
    (U Q : Subgroup G) (χ : U →* ℂˣ) (a : Fˣ →* G) (D : Fˣ → Y →L[F] Y) (C : ℝ),
    let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
    Topology.IsEmbedding i → Function.Injective ρ → 0 ∈ e.source → e 0 = 1 →
    (∀ y ∈ e.source, ρ (e y) = exp (i y)) →
    (∀ m y, i (b m y) = i m * i y - i y * i m) →
    (∀ m y, β (d m) y = β x (b m y)) →
    (∀ m, q (q m) = q m) → (∀ m y, β (d m) y = -β (d y) m) →
    (∀ m y, β (d (q m)) y = β (d m) (y - q y)) →
    (∀ z, d z = 0 → q z = 0) → (∀ z, q z = 0 → β x z = 0) →
    IsClosed (U : Set G) → IsClosed (Q : Set G) → IsLocallyConstant χ → 0 < C →
    (∀ (t : Fˣ) y, y ∈ e.source → D t y ∈ e.source → e (D t y) = a t * e y * (a t)⁻¹) →
    (∀ᶠ y in 𝓝 (0 : Y), ∀ t : Fˣ,
      let g := a t * e y * (a t)⁻¹
      (g ∈ U ↔ q y = y) ∧ (g ∈ Q ↔ q y = 0) ∧
      ∀ u : U, g = u.val → (χ u)⁻¹ = inversePhase ψ β x t y) →
    (∀ t : Fˣ, ‖(t : F)‖ ≤ 1 → ∀ y,
      (q y = y → ‖D t⁻¹ y‖ ≤ ‖(t : F)‖ ^ 2 * (C * ‖y‖)) ∧
      (q y = 0 → ‖D t y‖ ≤ C * ‖y‖)) →
    (∀ s : Fˣ, ‖(s : F)‖ < 1 → ∀ u : U,
      Tendsto (fun n : ℕ => (a (s ^ n))⁻¹ * u.val * a (s ^ n)) atTop (𝓝 1)) →
    ∃ (L : AddSubgroup Y) (s : Fˣ),
      let t := fun n : ℕ => s ^ n
      let B := hB.annihilator (L : Set Y)
      IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧ ‖(s : F)‖ < 1 ∧
      Tendsto (fun n => (t n : F)) atTop (𝓝 0) ∧
      (∀ c : Fˣ, ∀ y, d y ∈ scaledSubgroup B c ↔
        y ∈ scaledSubgroup L c ⊔ (LinearMap.ker d).toAddSubgroup) ∧
      ∀ [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
        [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
        [MeasurableSpace Y] [MulAction G Y] (dY : AdditiveHaarMeasure Y)
        (R : Distribution Y) (m : ℕ),
        (∃ V ∈ 𝓝 (0 : Y), ∀ W ⊆ V, IsOpen W → IsCompact W →
          ∀ g : G, μ.real ((fun y => g * e y * g⁻¹) '' W) = dY.measure.real W) →
        OrbitPatch G x R m (fun n => dilationRadius (t n))
          (fun n => {y : Y | y - x ∈ scaledSubgroup B (t n)}) →
        WhittakerLattices.{g,0,0,0} μ U χ ψ hs hn dY e x R m

end Langlands.Endoscopy.Generic
