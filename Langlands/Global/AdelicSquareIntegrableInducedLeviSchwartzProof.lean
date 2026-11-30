import Langlands.Global.AdelicSquareIntegrableInducedSiegelDecayReduction
import Langlands.Global.AdelicSquareIntegrableInducedSiegelDecayProof

/-! # The weighted Schwartz estimate for `A^2_P` on the Levi quotient

Delorme 2023, §3.4 (`A^2(G) ⊂ C(G)`, from Mœglin–Waldspurger I.4.1 and I.4.11), applied to the
Levi subgroup `M = M_J` of a standard parabolic `P = P_J`, in the weighted `L²` form on
`K × M(F) \ M(𝔸)^1` used for the pairing with the weak constant term.

`squareIntegrableInducedFormLeviSchwartz` proves
`SquareIntegrableInducedFormLeviSchwartzStatement` by applying the reduction
`squareIntegrableInducedFormLeviSchwartz_of_siegelDecay` to the Siegel-set decay theorem
`squareIntegrableInducedFormSiegelDecay`. -/

namespace Langlands.Global

/-- **Weighted Schwartz estimate for `A^2_P` on the Levi quotient** (Delorme 2023, §3.4, from
Mœglin–Waldspurger I.4.1 and I.4.11 for the Levi subgroup). For every `φ ∈ A^2_P` and every
`n`, the function `(k, m) ↦ φ(m k) σ_{[M]}(m)^n` is square integrable on
`K × M(F) \ M(𝔸)^1` for the pairing measure. -/
theorem squareIntegrableInducedFormLeviSchwartz :
    SquareIntegrableInducedFormLeviSchwartzStatement :=
  squareIntegrableInducedFormLeviSchwartz_of_siegelDecay squareIntegrableInducedFormSiegelDecay

end Langlands.Global
