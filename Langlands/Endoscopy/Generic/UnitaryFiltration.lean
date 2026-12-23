import Langlands.Endoscopy.Generic.AdjointChart
import Langlands.Endoscopy.Generic.SignedDirections
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientStatement

/-! # Ordinary Whittaker tests for the quasi-split unitary group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered Whittaker
open UnitaryRegular QuasiSplitUnitary TraceCartan GeneralLinear
open scoped _root_.Topology

/-- Restriction of the ambient upper unipotent character with trace scaled
to match the chosen multiple of the half-trace form. -/
def unitaryWhittaker {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [TopologicalSpace F] [IsTopologicalRing F]
    [TopologicalSpace E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (n : ℕ)
    (ψ : UnitaryAdditiveCharacter F) (c : Fˣ) :
    (upperUnipotent (n+1) E).subgroupOf (groupOf σ (n+1)) →* ℂˣ :=
  (standardCharacter ((ψ.scale (c / Units.mk0 (2 : F) two_ne_zero)).tracePullback
    (E := E)) n).comp ((groupOf σ (n+1)).subtype.subgroupComap (upperUnipotent (n+1) E))

/-- The unitary projection and cocharacter give a matching lattice for
the ordinary Whittaker test at the opposite shift. -/
def UnitaryFiltrationStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ)
    (ψ : UnitaryAdditiveCharacter F) (c : Fˣ),
    letI := LocalGalois.localNormedField F
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    letI := LocalField.FiniteExtension.normedAlgebra F (Extension a)
    letI : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
    let G := groupOf (conjugation a) (n+1)
    let Y := lieSpace a (n+1)
    let U := (upperUnipotent (n+1) (Extension a)).subgroupOf G
    let χ := unitaryWhittaker (conjugation a) n ψ c
    let β := (c : F) • lieTrace a (n+1)
    letI := unitaryLinearAdjoint a (n+1)
    ∀ [IsModuleTopology F Y] (e : OpenPartialHomeomorph Y G),
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (e y).val.val = NormedSpace.exp y.val) →
    IsClosed (U : Set G) ∧ IsLocallyConstant χ ∧
    ∃ (x : Y) (d : Module.End F Y) (L : AddSubgroup Y) (s : Fˣ)
      (hs : β.IsSymm) (hn : β.Nondegenerate),
      let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
      let B := hB.annihilator (L : Set Y)
      let t := fun k : ℕ => s ^ k
      x.val = opposite n (Extension a) ∧ IsNilpotent x.val ∧ x.val ^ n ≠ 0 ∧
      (∀ m, (d m).val = x.val * m.val - m.val * x.val) ∧
      IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
      (∀ z : Fˣ, ∀ y, d y ∈ scaledSubgroup B z ↔
        y ∈ scaledSubgroup L z ⊔ (LinearMap.ker d).toAddSubgroup) ∧
      Tendsto (fun k => (t k : F)) atTop (𝓝 0) ∧
      ∀ [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
        [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
        [MeasurableSpace Y] (dY : AdditiveHaarMeasure Y) (R : Distribution Y) (m : ℕ),
        (∃ V ∈ 𝓝 (0 : Y), ∀ W ⊆ V, IsOpen W → IsCompact W →
          ∀ g : G, μ.real ((fun y => g * e y * g⁻¹) '' W) = dY.measure.real W) →
        OrbitPatch G x R m (fun k => dilationRadius (t k))
          (fun k => {y : Y | y - x ∈ scaledSubgroup B (t k)}) →
        WhittakerLattices.{0,0,0,0} μ U χ ψ hs hn dY e x R m

end Langlands.Endoscopy.Generic
