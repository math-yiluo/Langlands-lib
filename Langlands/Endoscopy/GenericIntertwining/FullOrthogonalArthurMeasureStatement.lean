import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure
import Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts
import Langlands.Endoscopy.Classical.TitsEvenFull

/-! # Properties of Arthur's measures for the quasi-split full orthogonal group `O_{2m+2}`

Three statements on the measures `fullOrthogonalArthurMeasure F m d μF Q Q'` on the quotients
`(N_Q ∩ N_{Q'}) \ N_{Q'}`, for `Q, Q'` among the parabolic decompositions with the Levi
factor of a standard parabolic that are conjugate to standard ones: they are nonzero, finite
on compact sets and invariant under right translation by `N_{Q'}`; they are compatible with
the chamber distance (iterated integrals, total mass one on the diagonal); and conjugation by
a Tits lift of a signed permutation, read in the split coordinates of a square root of `d`
over an extension, carries them to the measures of the conjugate pairs.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

open LocalFactor.PadicAbelian ClassicalTits.Even

/-- For a Haar measure `μF` on `F` in the subtype of `ψ`-self-dual ones, a standard parabolic
`fullParabolic hf F s` of the full orthogonal group `ClassicalTits.Even.fullPoints m d`
(given by a proof `hf` of `FullParabolicStatement`) and `S` the parabolic
decompositions with Levi factor `M = (fullParabolic hf F s).M` that are conjugate to standard
ones, every `μ Q Q'` with `Q, Q' ∈ S` is nonzero, finite on compact sets and invariant under
right translation by `N_{Q'}`, the hypotheses on the measures in `HasUnramifiedProducts`. -/
def FullOrthogonalArthurMeasureBasicStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (s : EvenOrthogonal.StandardFlag m d),
    letI : ∀ Q Q' : LeviParabolic (fullParabolic hf F s).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    ∀ Q ∈ parabolicsWithLevi (fun t => fullParabolic hf F t) (fullParabolic hf F s).M,
      ∀ Q' ∈ parabolicsWithLevi (fun t => fullParabolic hf F t) (fullParabolic hf F s).M,
        fullOrthogonalArthurMeasure F m d μF Q Q' ≠ 0 ∧
          IsFiniteMeasureOnCompacts (fullOrthogonalArthurMeasure F m d μF Q Q') ∧
          ∀ y : Q'.N, MeasurePreserving
            (QuotientIntegration.rightTranslate ((movedRadical Q.N 1).subgroupOf Q'.N) y)
            (fullOrthogonalArthurMeasure F m d μF Q Q')
            (fullOrthogonalArthurMeasure F m d μF Q Q')

/-- In the setting of `FullOrthogonalArthurMeasureBasicStatement`, the family
`fullOrthogonalArthurMeasure F m d μF` is compatible on `S` with the chamber distance
(`LeviParabolic.MeasuresCompatibleOn`): total mass one on the diagonal and the iterated
integral formula where the chamber distance is additive. -/
def FullOrthogonalArthurMeasureCompatibleStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (s : EvenOrthogonal.StandardFlag m d),
    letI : ∀ Q Q' : LeviParabolic (fullParabolic hf F s).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    LeviParabolic.MeasuresCompatibleOn
      (parabolicsWithLevi (fun t => fullParabolic hf F t) (fullParabolic hf F s).M)
      (chamberDistance (fun t => fullParabolic hf F t) (fullParabolic hf F s).M)
      (fullOrthogonalArthurMeasure F m d μF)

/-- Let `K` be a field over `F` containing a square root `r` of `d`, and let
`x : Lift (fullParabolic hf F s) (fullParabolic hf F t)` be a Weyl lift whose
representative, read in the split coordinates `ClassicalTits.Even.fullFrame m d r hr` over
`K`, is the Tits matrix `ClassicalTits.matrix .even K a` of a signed permutation `a` (an odd
number of sign changes gives an element of determinant `-1`). Let `Q, Q'` be
in the set `S` of `FullOrthogonalArthurMeasureBasicStatement` for `s`, with `x̃ Q x̃⁻¹ = R` and
`x̃ Q' x̃⁻¹ = R'` (`Lift.Transports`). Then conjugation by `x̃` carries `μ Q Q'` to `μ R R'`:
for functions `Φ` on `(N_Q ∩ N_{Q'}) \ N_{Q'}` and `Φ'` on `(N_R ∩ N_{R'}) \ N_{R'}` with
`Φ (y) = Φ' (x̃ y x̃⁻¹)`, the integrals of `Φ` and `Φ'` agree. -/
def FullOrthogonalArthurMeasureTransportStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
    (hr : r ^ 2 = algebraMap F.Carrier K d) (s t : EvenOrthogonal.StandardFlag m d)
    (a : ClassicalTits.Signed (m + 1))
    (x : Lift (fullParabolic hf F s) (fullParabolic hf F t)),
    (fullFrame m d r hr).read x.rep = ClassicalTits.matrix .even K a →
    ∀ Q ∈ parabolicsWithLevi (fun e => fullParabolic hf F e) (fullParabolic hf F s).M,
      ∀ Q' ∈ parabolicsWithLevi (fun e => fullParabolic hf F e) (fullParabolic hf F s).M,
        ∀ (R R' : LeviParabolic (fullParabolic hf F t).M),
          x.Transports Q R → x.Transports Q' R' →
          ∀ (Φ : WeylQuotient Q.N Q'.N 1 → ℝ≥0∞) (Φ' : WeylQuotient R.N R'.N 1 → ℝ≥0∞),
            (∀ (y : Q'.N) (y' : R'.N), (y' : fullPoints m d) =
                x.rep * y * x.rep⁻¹ → Φ (Quotient.mk _ y) = Φ' (Quotient.mk _ y')) →
            ∫⁻ z, Φ z ∂(fullOrthogonalArthurMeasure F m d μF Q Q') =
              ∫⁻ z, Φ' z ∂(fullOrthogonalArthurMeasure F m d μF R R')

end Langlands.Endoscopy.GenericIntertwining
