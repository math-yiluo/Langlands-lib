import Langlands.Endoscopy.Generic.UnitaryCoefficient
import Langlands.Endoscopy.Generic.EvenDatum

/-! # Character expansion at the rational even orthogonal Whittaker orbit -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Tempered Whittaker
open EvenOrthogonal EvenShift
universe i v

/-- A common normalization of the Haar measure for all characters and trace
scales, with the orbital distribution at the pinned point normalized using
any frame of its centralizer. -/
def EvenCoefficientStatement : Prop :=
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
      ∃ (x : Y) (L : AddSubgroup Y), x.val = (2 : F)⁻¹ • shift m F ∧
        IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
        ∀ {J : Type} [Fintype J] [MeasurableSpace (J → F)] [BorelSpace (J → F)]
          (db : Measure (J → F)) [db.IsAddHaarMeasure] (C : (J → F) →L[F] Y) (w : ℂ),
          Function.Injective C → (∀ z : Y, Commute z.val x.val ↔ z ∈ C.range) →
          let q := (dY.measure.real (L : Set Y) : ℂ) / (db.real (C ⁻¹' (L : Set Y)) : ℂ)
          q ≠ 0 ∧ ∃ A : OrbitTerm (r • μ) Y, A.x = x ∧ A.weight = w ∧ A.FrameMass e C db q ∧
            WhittakerExpansion.{i,v} (r • μ) ψ ((c : F) • lieTrace m d) dY U
              (evenWhittaker m d ψ c) e x A.integral {y : Y | IsNilpotent y.val} (2*m*(m+1))

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.EvenCoefficientStatement
