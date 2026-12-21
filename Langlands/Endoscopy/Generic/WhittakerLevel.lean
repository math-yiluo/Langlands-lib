import Langlands.Endoscopy.Tempered.WhittakerFiltrationStatement
import Langlands.Endoscopy.Tempered.OrbitCellStatement
import Mathlib.Analysis.Asymptotics.Defs

/-! # Compact Whittaker types with a uniform quadratic conductor -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Filter Tempered Hecke.TestFunction
open scoped Pointwise _root_.Topology Asymptotics
universe g w

/-- Whittaker coordinates give compact types with a conductor uniform over
levels and character data, and intertwiner control on half the lattice. -/
def WhittakerLevelStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F]
    {E : Type} [NormedAddCommGroup E] [NormedSpace F E]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] (μ : Measure G) (e : OpenPartialHomeomorph E G)
    (L : AddSubgroup E) (W : Set E) (t : ℕ → Fˣ) {N : Type w} [NormedRing N] (ρ : G →* N),
    IsCompact (L : Set E) → IsOpen (L : Set E) → W ∈ 𝓝 (0 : E) →
    Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    (fun v => v) =O[𝓝 0] (fun v => ρ (e v) - 1) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      let B := scaledSubgroup L (t n)
      ∀ (U Q : Subgroup G) (χ : U →* ℂˣ) (K : OpenSubgroup G) (a : G)
        (M Z J : AddSubgroup E) (b : E →+ E →+ E) (α : AddChar E ℂˣ),
        IsClosed (U : Set G) → IsClosed (Q : Set G) → IsLocallyConstant χ →
        WhittakerCoordinates U χ Q K a e B M Z J b α →
        (∀ v ∈ W, α ((t n : F) ^ 2 • v) = 1) →
        ∃ C : CompactType μ, C.K = K ∧ C.Factored U χ Q ∧
          CommonPhase.{g,0,0} e B (pullback (Distribution.conjugationHomeomorph a) C.f)
            (fun v => (μ.real (C.K : Set G) : ℂ)⁻¹ * (α v : ℂ)) ∧
          (∀ k : C.K, ‖ρ ((MulAut.conj a).symm k) - 1‖ ≤ c * ‖(t n : F)‖ ^ 2 → C.η k = 1) ∧
          ∀ q : E →+ E, (∀ v ∈ B, q v ∈ B) → (∀ v ∈ Z, q v = 0) →
            ∀ v, v + v ∈ B → q v = v → C.Intertwines (a * e v * a⁻¹) → a * e v * a⁻¹ ∈ C.K

end Langlands.Endoscopy.Generic
