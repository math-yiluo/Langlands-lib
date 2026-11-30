import Langlands.Representation.Aubert.General.RationalCorrectedGradedVanishingReduction
import Langlands.Representation.Aubert.General.RationalSupportCategoryJacquetVanishingProof

/-! # Rational corrected graded vanishing: proof -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Aubert's erratum, pp. 4688–4689, with the Ban–Jantzen double-coset
correction, on the actual standard rational-point families: for `E` in the
actual support category of `L_I`, a change of the support filtration of
`r_I(E_J)` at the `n`-th length-ordered Weyl element `w` forces, for every
normalizer lift `m` of `w⁻¹`, a standard `K ⊆ J` with
`x ∈ levi i ν I ↔ m⁻¹ * x * m ∈ levi i ν K` for all `x`. The conditional
reduction from support-category Jacquet vanishing is applied to the proof of
that statement. -/
theorem rationalCorrectedGradedVanishing :
    RationalCorrectedGradedVanishingStatement.{u, v} :=
  rationalCorrectedGradedVanishingStatement_of_jacquetVanishing.{u, v}
    rationalSupportCategoryJacquetVanishing.{u, v}

end Langlands.Aubert.General.RationalPointFamily
