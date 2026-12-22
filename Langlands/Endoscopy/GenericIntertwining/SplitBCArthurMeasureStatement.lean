import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasure
import Langlands.Endoscopy.Classical.TitsSplitBC

/-! # Properties of Arthur's measures for `Sp_{2n}` and `SO_{2n+1}`

Three statements on the measures `splitBCArthurMeasure F b n μF Q Q'` on the quotients
`(N_Q ∩ N_{Q'}) \ N_{Q'}`, for `Q, Q'` among the parabolic decompositions with the Levi
factor of a standard parabolic that are conjugate to standard ones: they are nonzero, finite
on compact sets and invariant under right translation by `N_{Q'}`; they are compatible with
the chamber distance (iterated integrals, total mass one on the diagonal); and conjugation by
a Tits lift of a signed permutation carries them to the measures of the conjugate pairs.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints

namespace Langlands.Endoscopy.GenericIntertwining

universe u

open LocalFactor.PadicAbelian

/-- For a Haar measure `μF` on `F` in the subtype of `ψ`-self-dual ones, a standard parabolic
`std c` of `SplitBC.points b n F` and `S` the parabolic decompositions with Levi factor
`M = (std c).M` that are conjugate to standard ones, every `μ Q Q'` with `Q, Q' ∈ S` is
nonzero, finite on compact sets and invariant under right translation by `N_{Q'}`, the
hypotheses on the measures in `HasUnramifiedProducts`. -/
def SplitBCArthurMeasureBasicStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (c : EvenOrthogonal.Cuts n),
    letI : ∀ Q Q' : LeviParabolic (SplitBC.standardParabolic (b := b) F c).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    ∀ Q ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M,
      ∀ Q' ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M,
        splitBCArthurMeasure F b n μF Q Q' ≠ 0 ∧
          IsFiniteMeasureOnCompacts (splitBCArthurMeasure F b n μF Q Q') ∧
          ∀ y : Q'.N, MeasurePreserving
            (QuotientIntegration.rightTranslate ((movedRadical Q.N 1).subgroupOf Q'.N) y)
            (splitBCArthurMeasure F b n μF Q Q') (splitBCArthurMeasure F b n μF Q Q')

/-- In the setting of `SplitBCArthurMeasureBasicStatement`, the family
`splitBCArthurMeasure F b n μF` is compatible on `S` with the chamber distance
(`LeviParabolic.MeasuresCompatibleOn`): total mass one on the diagonal and the iterated
integral formula where the chamber distance is additive. -/
def SplitBCArthurMeasureCompatibleStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (c : EvenOrthogonal.Cuts n),
    letI : ∀ Q Q' : LeviParabolic (SplitBC.standardParabolic (b := b) F c).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    LeviParabolic.MeasuresCompatibleOn
      (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M)
      (chamberDistance (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M)
      (splitBCArthurMeasure F b n μF)

/-- Let `x : Lift (std c) (std d)` be a Weyl lift whose representative is the Tits matrix
`ClassicalTits.matrix` of a signed permutation `a`, and let `Q, Q'` be in the set `S` of
`SplitBCArthurMeasureBasicStatement` for `std c`, with `x̃ Q x̃⁻¹ = R` and `x̃ Q' x̃⁻¹ = R'`
(`Lift.Transports`). Then conjugation by `x̃` carries `μ Q Q'` to `μ R R'`: for functions
`Φ` on `(N_Q ∩ N_{Q'}) \ N_{Q'}` and `Φ'` on `(N_R ∩ N_{R'}) \ N_{R'}` with
`Φ (y) = Φ' (x̃ y x̃⁻¹)`, the integrals of `Φ` and `Φ'` agree. -/
def SplitBCArthurMeasureTransportStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (c d : EvenOrthogonal.Cuts n) (a : ClassicalTits.Signed n)
    (x : Lift (SplitBC.standardParabolic (b := b) F c) (SplitBC.standardParabolic (b := b) F d)),
    (ClassicalTits.BC.frame F b n).read x.rep =
      ClassicalTits.matrix (ClassicalTits.BC.kind b) F.Carrier a →
    ∀ Q ∈ parabolicsWithLevi (fun e => SplitBC.standardParabolic (b := b) F e)
        (SplitBC.standardParabolic (b := b) F c).M,
      ∀ Q' ∈ parabolicsWithLevi (fun e => SplitBC.standardParabolic (b := b) F e)
        (SplitBC.standardParabolic (b := b) F c).M,
        ∀ (R R' : LeviParabolic (SplitBC.standardParabolic (b := b) F d).M),
          x.Transports Q R → x.Transports Q' R' →
          ∀ (Φ : WeylQuotient Q.N Q'.N 1 → ℝ≥0∞) (Φ' : WeylQuotient R.N R'.N 1 → ℝ≥0∞),
            (∀ (y : Q'.N) (y' : R'.N), (y' : SplitBC.points b n F.Carrier) =
                x.rep * y * x.rep⁻¹ → Φ (Quotient.mk _ y) = Φ' (Quotient.mk _ y')) →
            ∫⁻ z, Φ z ∂(splitBCArthurMeasure F b n μF Q Q') =
              ∫⁻ z, Φ' z ∂(splitBCArthurMeasure F b n μF R R')

end Langlands.Endoscopy.GenericIntertwining
