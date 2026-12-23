import Langlands.Endoscopy.Generic.AdjointChart
import Langlands.Endoscopy.Generic.EvenDatum
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientStatement

/-! # Whittaker lattices for the rational even special orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered Whittaker
open EvenOrthogonal EvenShift
open scoped _root_.Topology
universe v

/-- The regular point dual to the scaled pinned character admits a matching
lattice and the ordinary Whittaker tests for a matrix exponential chart. -/
def EvenFiltrationStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ) (ψ : UnitaryAdditiveCharacter F) (c : Fˣ),
    let G := evenPoints m d
    let Y := lieSpace m d
    let U := evenUnipotent m d
    let χ := evenWhittaker m d ψ c
    let β := (c : F) • lieTrace m d
    letI := evenLinearAdjoint m d
    ∀ [IsModuleTopology F Y] (e : OpenPartialHomeomorph Y G),
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (e y).val.val = NormedSpace.exp y.val) →
    IsClosed (U : Set G) ∧ IsLocallyConstant χ ∧
    ∃ (x : Y) (D : Module.End F Y) (L : AddSubgroup Y) (s : Fˣ)
      (hs : β.IsSymm) (hn : β.Nondegenerate),
      let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
      let B := hB.annihilator (L : Set Y)
      let t := fun k : ℕ => s ^ k
      x.val = (2 : F)⁻¹ • shift m F ∧ IsNilpotent x.val ∧ x.val ^ (2*m) ≠ 0 ∧
      EvenNegative.{v} m d x.val ∧ (∀ y, (D y).val = x.val * y.val - y.val * x.val) ∧
      IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
      (∀ z : Fˣ, ∀ y, D y ∈ scaledSubgroup B z ↔
        y ∈ scaledSubgroup L z ⊔ (LinearMap.ker D).toAddSubgroup) ∧
      Tendsto (fun k => (t k : F)) atTop (𝓝 0) ∧
      ∀ [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
        [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
        [MeasurableSpace Y] (dY : AdditiveHaarMeasure Y) (R : Distribution Y) (r : ℕ),
        (∃ V ∈ 𝓝 (0 : Y), ∀ W ⊆ V, IsOpen W → IsCompact W →
          ∀ g : G, μ.real ((fun y => g * e y * g⁻¹) '' W) = dY.measure.real W) →
        OrbitPatch G x R r (fun k => dilationRadius (t k))
          (fun k => {y : Y | y - x ∈ scaledSubgroup B (t k)}) →
        WhittakerLattices.{0,0,0,0} μ U χ ψ hs hn dY e x R r

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.EvenFiltrationStatement
