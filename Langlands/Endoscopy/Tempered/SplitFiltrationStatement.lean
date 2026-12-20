import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement
import Langlands.Endoscopy.Tempered.WhittakerFiltrationStatement
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Whittaker lattices for split symplectic and odd special orthogonal groups -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.SplitBC
open Filter NormedSpace MeasureTheory Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation

/-- Choose an exponential chart, a pinned opposite element and an adapted
lattice. An orbital patch and agreement of Haar measures in this chart then
give the ordinary Whittaker lattice tests. -/
def SplitFiltrationStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : Family) (n : ℕ) (ψ : UnitaryAdditiveCharacter F)
    [IsModuleTopology F (lieSpace b n F)],
    let G := points b n F
    let Y := lieSpace b n F
    let β := lieTrace b n F
    letI := adjointAction b n F
    ∃ (e : OpenPartialHomeomorph Y G) (X : Y) (c : Fin n → F)
      (d : Y →ₗ[F] Y) (L : AddSubgroup Y) (t : ℕ → Fˣ)
      (hs : β.IsSymm) (hn : β.Nondegenerate),
      let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
      let B := hB.annihilator (L : Set Y)
      0 ∈ e.source ∧ e 0 = 1 ∧ (∀ m ∈ e.source, (e m).val.val = exp m.val) ∧
      (∀ i, c i ≠ 0) ∧ X.val = ∑ i : Fin n, c i • negativeSimple b F i ∧
      (∃ g : G, g ∈ torus b n F ∧
        X.val = g.val.val * (∑ i : Fin n, negativeSimple b F i) * (g.val⁻¹).val) ∧
      (∀ m, (d m).val = X.val * m.val - m.val * X.val) ∧
      IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
      (∀ s : Fˣ, ∀ m, d m ∈ scaledSubgroup B s ↔
        m ∈ scaledSubgroup L s ⊔ (LinearMap.ker d).toAddSubgroup) ∧
      Tendsto (fun k => (t k : F)) atTop (𝓝 0) ∧
      ∀ [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
        [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
        [MeasurableSpace Y] (dY : AdditiveHaarMeasure Y) (D : Distribution Y) (m : ℕ),
        (∃ V ∈ 𝓝 (0 : Y), ∀ W ⊆ V, IsOpen W → IsCompact W →
          ∀ a : G, μ.real ((fun y => a * e y * a⁻¹) '' W) = dY.measure.real W) →
        OrbitPatch G X D m (fun k => dilationRadius (t k))
          (fun k => {y : Y | y - X ∈ scaledSubgroup B (t k)}) →
        WhittakerLattices.{0,0,0,0} μ (unipotent b n F) (whittaker b n ψ.complex) ψ hs hn dY e X D m

end Langlands.Endoscopy.SplitBC
