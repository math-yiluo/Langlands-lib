import Langlands.Endoscopy.Generic.EvenFiltration
import Langlands.Endoscopy.Generic.UnitaryFiltration
import Langlands.Endoscopy.Generic.ClassicalPatch
import Langlands.Endoscopy.Generic.ClassicalGerms

/-! # Whittaker lattices matched to centralizer frames -/
noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Tempered Whittaker

open EvenOrthogonal EvenShift in
/-- Simultaneous choice of a polar lattice and orbital normalization. -/
def EvenMatchedFrames : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : PadicField.{0} p} (T : K.TopologicalData),
    let F := K.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
    letI := t2Space_of_finiteDimensional F F
    ∀ (m : ℕ) (d : Fˣ),
    let G := evenPoints m d
    let Y := lieSpace m d
    let U := evenUnipotent m d
    letI := evenLinearAdjoint m d
    ∀ [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [IsModuleTopology F Y]
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      [MeasurableSpace Y] [BorelSpace Y] (dY : AdditiveHaarMeasure Y)
      (e : OpenPartialHomeomorph Y G),
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (e y).val.val = NormedSpace.exp y.val) →
    ∃ (r : ℝ≥0) (_ : (r • μ).IsHaarMeasure), 0 < r ∧ (r • μ).IsMulRightInvariant ∧
      (∃ V ∈ 𝓝 (0 : Y), ∀ W ⊆ V, IsOpen W → IsCompact W →
        ∀ g : G, (r • μ).real ((fun y => g * e y * g⁻¹) '' W) = dY.measure.real W) ∧
      ∀ (ψ : UnitaryAdditiveCharacter F) (c : Fˣ),
      let β := (c : F) • lieTrace m d
      ∃ (x : Y) (L : AddSubgroup Y) (hs : β.IsSymm) (hn : β.Nondegenerate),
        x.val = (2 : F)⁻¹ • shift m F ∧
        IsNilpotent x.val ∧ x.val ^ (2*m) ≠ 0 ∧ EvenNegative.{0} m d x.val ∧
        IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
        (∀ D : Module.End F Y, (∀ z, (D z).val = x.val * z.val - z.val * x.val) →
          Module.finrank F (LinearMap.range D) = (2*m*(m+1)) ∧
          ∀ y, (∀ z ∈ L, ψ.complex (β z (D y)) = 1) ↔
            y ∈ L ⊔ (LinearMap.ker D).toAddSubgroup) ∧
        ∀ {J : Type} [Fintype J] [MeasurableSpace (J → F)] [BorelSpace (J → F)]
          (db : Measure (J → F)) [db.IsAddHaarMeasure] (C : (J → F) →L[F] Y) (w : ℂ),
          Function.Injective C → (∀ z : Y, Commute z.val x.val ↔ z ∈ C.range) →
          let q := (dY.measure.real (L : Set Y) : ℂ) / (db.real (C ⁻¹' (L : Set Y)) : ℂ)
          q ≠ 0 ∧ ∃ A : OrbitTerm (r • μ) Y, A.x = x ∧ A.weight = w ∧ A.FrameMass e C db q ∧
            QuotientOrbital (r • μ) x A.integral ∧
            WhittakerLattices.{0,0,0,0} (r • μ) U (evenWhittaker m d ψ c)
              ψ hs hn dY e x A.integral (2*m*(m+1))

open UnitaryRegular QuasiSplitUnitary TraceCartan GeneralLinear in
/-- Simultaneous choice of a polar lattice and orbital normalization. -/
def UnitaryMatchedFrames : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalGalois.localNormedField F
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    letI := LocalField.FiniteExtension.normedAlgebra F (Extension a)
    letI : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
    let G := groupOf (conjugation a) (n+1)
    let Y := lieSpace a (n+1)
    let U := (upperUnipotent (n+1) (Extension a)).subgroupOf G
    letI := unitaryLinearAdjoint a (n+1)
    ∀ [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [IsModuleTopology F Y]
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      [MeasurableSpace Y] [BorelSpace Y] (dY : AdditiveHaarMeasure Y)
      (e : OpenPartialHomeomorph Y G),
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (e y).val.val = NormedSpace.exp y.val) →
    ∃ (r : ℝ≥0) (_ : (r • μ).IsHaarMeasure), 0 < r ∧ (r • μ).IsMulRightInvariant ∧
      (∃ V ∈ 𝓝 (0 : Y), ∀ W ⊆ V, IsOpen W → IsCompact W →
        ∀ g : G, (r • μ).real ((fun y => g * e y * g⁻¹) '' W) = dY.measure.real W) ∧
      ∀ (ψ : UnitaryAdditiveCharacter F) (c : Fˣ),
      let β := (c : F) • lieTrace a (n+1)
      ∃ (x : Y) (L : AddSubgroup Y) (hs : β.IsSymm) (hn : β.Nondegenerate),
        x.val = opposite n (Extension a) ∧
        IsNilpotent x.val ∧ x.val ^ n ≠ 0 ∧
        IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
        (∀ D : Module.End F Y, (∀ z, (D z).val = x.val * z.val - z.val * x.val) →
          Module.finrank F (LinearMap.range D) = ((n+1)*n) ∧
          ∀ y, (∀ z ∈ L, ψ.complex (β z (D y)) = 1) ↔
            y ∈ L ⊔ (LinearMap.ker D).toAddSubgroup) ∧
        ∀ {J : Type} [Fintype J] [MeasurableSpace (J → F)] [BorelSpace (J → F)]
          (db : Measure (J → F)) [db.IsAddHaarMeasure] (C : (J → F) →L[F] Y) (w : ℂ),
          Function.Injective C → (∀ z : Y, Commute z.val x.val ↔ z ∈ C.range) →
          let q := (dY.measure.real (L : Set Y) : ℂ) / (db.real (C ⁻¹' (L : Set Y)) : ℂ)
          q ≠ 0 ∧ ∃ T : OrbitTerm (r • μ) Y, T.x = x ∧ T.weight = w ∧ T.FrameMass e C db q ∧
            QuotientOrbital (r • μ) x T.integral ∧
            WhittakerLattices.{0,0,0,0} (r • μ) U (unitaryWhittaker (conjugation a) n ψ c)
              ψ hs hn dY e x T.integral ((n+1)*n)

/-- Both classical series have matched frames for every scaled pairing. -/
def MatchedFramesStatement : Prop := EvenMatchedFrames ∧ UnitaryMatchedFrames

end Langlands.Endoscopy.Generic
