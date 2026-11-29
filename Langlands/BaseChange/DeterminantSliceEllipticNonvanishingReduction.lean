import Langlands.BaseChange.DeterminantSliceEllipticNonvanishing
import Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterStatement
import Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityStatement

/-!
# Elliptic orbital nonvanishing from the simple local trace formula

`DeterminantSliceEllipticNonvanishingReductionStatement` is the implication from the simple
local trace formula for pseudo-coefficients normalized on determinant slices
(`DeterminantSliceEllipticOrbitalCharacterStatement`) and the constancy of the character of a
square-integrable representation near `1` (`SquareIntegrableCharacterNearIdentityStatement`) to
the elliptic orbital nonvanishing `DeterminantSliceEllipticNonvanishingStatement`
(Henniart–Lemaire 2011, II.6.7). The theorem `determinantSliceEllipticNonvanishing_reduction`
proves it. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

universe u uV

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The simple local trace formula for pseudo-coefficients normalized on determinant slices and
the constancy of discrete-series characters near `1` imply that such pseudo-coefficients have
nonzero orbital integrals at the regular elliptic elements near `1` (Henniart–Lemaire 2011,
II.6.7). -/
def DeterminantSliceEllipticNonvanishingReductionStatement : Prop :=
  DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV} →
    SquareIntegrableCharacterNearIdentityStatement.{u, uV} →
      DeterminantSliceEllipticNonvanishingStatement.{u, uV}

/-- Proof of `DeterminantSliceEllipticNonvanishingReductionStatement`: on the neighbourhood of
`1` where the character of `π` is a nonzero constant `c`, intersected with the open subgroup
`|det| = 1`, every orbital integral is a positive multiple of `conj c`. -/
theorem determinantSliceEllipticNonvanishing_reduction :
    DeterminantSliceEllipticNonvanishingReductionStatement.{u, uV} := by
  intro hK hC F _ _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  intro V _ _ π hπ hirr hsq χ hχ μ _ f ha hb hnorm
  obtain ⟨c, hc0, U, hU, hUc⟩ := hC F n hn V π hπ hirr hsq
  refine ⟨U ∩ ((determinantNorm F n).ker : Set (GeneralLinear n F)),
    Filter.inter_mem hU ((isOpen_determinantNorm_ker F n).mem_nhds (one_mem _)), ?_⟩
  rintro γ ⟨hγU, hγker⟩ hγ μγ _ _ νγ hcomp
  obtain ⟨c', hc'pos, heq⟩ :=
    hK F n hn V π hπ hirr hsq χ hχ μ f ha hb hnorm γ hγ hγker μγ νγ hcomp c (hUc γ hγU hγ)
  rw [heq]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc'pos.ne') (star_ne_zero.2 hc0)

end Langlands.BaseChange
