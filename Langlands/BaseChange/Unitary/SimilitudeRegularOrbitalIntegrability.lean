import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # Convergence of regular orbital integrals for unramified unitary similitudes -/

noncomputable section

set_option autoImplicit false

open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- Ordinary orbital integrals at regular semisimple elements of the base similitude
group, and `σ`-twisted orbital integrals at upper elements whose ordered cyclic norm is
regular semisimple, converge absolutely for every Schwartz–Bruhat function. The quotient
measures are arbitrary measures compatible with the volume-one ambient Haar measure and a
right-invariant Haar measure on the (twisted) centralizer. -/
def UnramifiedSimilitudeRegularOrbitalIntegrability : Prop :=
  (∀ x : D.base.G, D.base.IsRegularSemisimple x →
    ∀ (f : SchwartzBruhat D.base.G)
      (m : Measure (twistedCentralizer (MonoidHom.id D.base.G) x)),
      m.IsHaarMeasure → ∀ hm : m.IsMulRightInvariant,
      ∀ ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id D.base.G) x)),
        (let _ := hm
         IsCompatible (twistedCentralizer (MonoidHom.id D.base.G) x) D.base.normalizedHaar m ν) →
        Integrable (twistedOrbitFunction (MonoidHom.id D.base.G) x (f : D.base.G → ℂ)) ν) ∧
  ∀ δ : D.upper.G, D.upper.IsRegularSemisimple (D.norm δ) →
    ∀ (φ : SchwartzBruhat D.upper.G)
      (m : Measure (twistedCentralizer D.action.toMonoidHom δ)),
      m.IsHaarMeasure → ∀ hm : m.IsMulRightInvariant,
      ∀ ν : Measure (LeftQuotient (twistedCentralizer D.action.toMonoidHom δ)),
        (let _ := hm
         IsCompatible (twistedCentralizer D.action.toMonoidHom δ) D.upper.normalizedHaar m ν) →
        Integrable (twistedOrbitFunction D.action.toMonoidHom δ (φ : D.upper.G → ℂ)) ν

end Langlands.BaseChange.Unitary
