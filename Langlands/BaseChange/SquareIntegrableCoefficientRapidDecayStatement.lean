import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CoefficientCutoff
import Langlands.JacquetLanglands.EssentiallySquareIntegrable

/-! # Rapid decay of the coefficients of square-integrable representations of `GL_n` -/

namespace Langlands.BaseChange

open JacquetLanglands

/-- Waldspurger's Corollary III.1.2 (2003) for `G = GL_n(F)` over a nonarchimedean local field,
on `G¹ = ker |det|`: let `π` be a representation of `G` that is square-integrable modulo the
center (`IsSquareIntegrable`: admissible, with a unitary central character, and with
square-integrable coefficients on `G / Z`). For every vector `v`, every smooth functional `ℓ`
and every real `r` there is `c` with
`|ℓ(π(g) v)| ≤ c · minorSphericalWeight(g) · (1 + matrixHeight(g))^(-r)` for all `g` with
`|det g| = 1`. -/
def SquareIntegrableCoefficientRapidDecayStatement.{u, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) {W : Type uV} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear n F) W), IsSquareIntegrable π →
      HarishChandraSchwartz.HasRapidlyDecreasingCoefficientsOn (minorSphericalWeight F n)
        (matrixHeight F n) (determinantNorm F n).ker π

end Langlands.BaseChange
