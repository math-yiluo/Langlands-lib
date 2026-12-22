import Langlands.Endoscopy.Generic.UnitaryOrbit
import Langlands.Endoscopy.Generic.QuotientOrbits

/-! # Unitary nilpotent orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.UnitaryRegular
open Generic QuasiSplitUnitary Tempered.TraceCartan MeasureTheory MulAction QuotientIntegration HarmonicAnalysis ActionOrbital

/-- Every unitary nilpotent orbit admits a quotient orbital distribution,
with convergence for every compatible quotient measure. -/
def UnitaryNilConvergenceStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    let G := groupOf (conjugation a) n
    let Y := lieSpace a n
    letI := unitaryAdjoint a n
    ∀ [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
      (x : Y), IsNilpotent x.val →
      (∃ D : Distribution Y, QuotientOrbital dg x D) ∧
      let H := stabilizer G x
      ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
        [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
        (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
        (ν : Measure (LeftQuotient H)),
        IsCompatible H dg dh ν →
        (∀ f : SchwartzBruhat Y, Integrable (orbitFunction G x f) ν) ∧
        ∃ D : Distribution Y, ∀ f : SchwartzBruhat Y, D f = orbitalIntegral G x ν f

end Langlands.Endoscopy.UnitaryRegular
