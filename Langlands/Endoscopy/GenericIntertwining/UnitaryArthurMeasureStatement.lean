import Langlands.Endoscopy.GenericIntertwining.UnitaryArthurMeasure
import Langlands.Endoscopy.Classical.TitsUnitary
import Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts

/-! # Properties of Arthur's measures for quasi-split unitary groups

Three statements on the measures `unitaryArthurMeasure F E b n μF Q Q'` on the quotients
`(N_Q ∩ N_{Q'}) \ N_{Q'}`, for `Q, Q'` among the parabolic decompositions with the Levi
factor of a standard parabolic that are conjugate to standard ones: they are nonzero, finite
on compact sets and invariant under right translation by `N_{Q'}`; they are compatible with
the chamber distance (iterated integrals, total mass one on the diagonal); and conjugation by
a Weyl lift whose matrix is the type `A` Tits matrix of a permutation carries them to the
measures of the conjugate pairs.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

open LocalFactor.PadicAbelian

/-- For a quadratic extension `E/F` of p-adic fields, a Haar measure `μF` on `F` in the
subtype of `ψ`-self-dual ones, a standard parabolic `std c` of the unitary group
`QuasiSplitUnitary.points F E b n` and `S` the parabolic decompositions with Levi factor
`M = (std c).M` that are conjugate to standard ones, every `μ Q Q'` with `Q, Q' ∈ S` is
nonzero, finite on compact sets and invariant under right translation by `N_{Q'}`, the
hypotheses on the measures in `HasUnramifiedProducts`. -/
def UnitaryArthurMeasureBasicStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) (n : ℕ)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (c : EvenOrthogonal.Cuts n),
    letI : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E b c).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    ∀ Q ∈ parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E b d)
        (QuasiSplitUnitary.standardParabolic F E b c).M,
      ∀ Q' ∈ parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E b d)
        (QuasiSplitUnitary.standardParabolic F E b c).M,
        unitaryArthurMeasure F E b n μF Q Q' ≠ 0 ∧
          IsFiniteMeasureOnCompacts (unitaryArthurMeasure F E b n μF Q Q') ∧
          ∀ y : Q'.N, MeasurePreserving
            (QuotientIntegration.rightTranslate ((movedRadical Q.N 1).subgroupOf Q'.N) y)
            (unitaryArthurMeasure F E b n μF Q Q') (unitaryArthurMeasure F E b n μF Q Q')

/-- In the setting of `UnitaryArthurMeasureBasicStatement`, the family
`unitaryArthurMeasure F E b n μF` is compatible on `S` with the chamber distance
(`LeviParabolic.MeasuresCompatibleOn`): total mass one on the diagonal and the iterated
integral formula where the chamber distance is additive. -/
def UnitaryArthurMeasureCompatibleStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) (n : ℕ)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (c : EvenOrthogonal.Cuts n),
    letI : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E b c).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    LeviParabolic.MeasuresCompatibleOn
      (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E b d)
        (QuasiSplitUnitary.standardParabolic F E b c).M)
      (chamberDistance (fun d => QuasiSplitUnitary.standardParabolic F E b d)
        (QuasiSplitUnitary.standardParabolic F E b c).M)
      (unitaryArthurMeasure F E b n μF)

/-- Let `x : Lift (std c) (std d)` be a Weyl lift whose representative has the matrix
`ClassicalTits.matrix .linear E a` of the frame `ClassicalTits.Unitary.frame F E b n` (the
type `A` Tits matrix of `a`, a permutation matrix with signs), and let `Q, Q'` be in the set
`S` of `UnitaryArthurMeasureBasicStatement` for `std c`, with `x̃ Q x̃⁻¹ = R` and
`x̃ Q' x̃⁻¹ = R'` (`Lift.Transports`). Then conjugation by `x̃` carries `μ Q Q'` to `μ R R'`:
for functions `Φ` on `(N_Q ∩ N_{Q'}) \ N_{Q'}` and `Φ'` on `(N_R ∩ N_{R'}) \ N_{R'}` with
`Φ (y) = Φ' (x̃ y x̃⁻¹)`, the integrals of `Φ` and `Φ'` agree. -/
def UnitaryArthurMeasureTransportStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) (n : ℕ)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (c d : EvenOrthogonal.Cuts n) (a : ClassicalTits.Signed (SplitBC.size b n))
    (x : Lift (QuasiSplitUnitary.standardParabolic F E b c)
      (QuasiSplitUnitary.standardParabolic F E b d)),
    (ClassicalTits.Unitary.frame F E b n).read x.rep =
      ClassicalTits.matrix .linear E.Carrier a →
    ∀ Q ∈ parabolicsWithLevi (fun e => QuasiSplitUnitary.standardParabolic F E b e)
        (QuasiSplitUnitary.standardParabolic F E b c).M,
      ∀ Q' ∈ parabolicsWithLevi (fun e => QuasiSplitUnitary.standardParabolic F E b e)
        (QuasiSplitUnitary.standardParabolic F E b c).M,
        ∀ (R R' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E b d).M),
          x.Transports Q R → x.Transports Q' R' →
          ∀ (Φ : WeylQuotient Q.N Q'.N 1 → ℝ≥0∞) (Φ' : WeylQuotient R.N R'.N 1 → ℝ≥0∞),
            (∀ (y : Q'.N) (y' : R'.N), (y' : QuasiSplitUnitary.points F E b n) =
                x.rep * y * x.rep⁻¹ → Φ (Quotient.mk _ y) = Φ' (Quotient.mk _ y')) →
            ∫⁻ z, Φ z ∂(unitaryArthurMeasure F E b n μF Q Q') =
              ∫⁻ z, Φ' z ∂(unitaryArthurMeasure F E b n μF R R')

end Langlands.Endoscopy.GenericIntertwining
