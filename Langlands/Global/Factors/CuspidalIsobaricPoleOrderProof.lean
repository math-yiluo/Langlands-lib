import Langlands.Global.Factors.CuspidalIsobaricPoleOrderLandauReduction
import Langlands.Global.Factors.CuspidalPairPoleProof

/-! # The pole order at `s = 1` of a cuspidal L-function against an isobaric sum

Getz–Hahn (2024), Lemma 11.8.1, for actual cuspidal realizations trivial on the split
components of their centres. The proof applies the reduction
`cuspidalIsobaricPoleOrderLandauReduction` to the completed pair-pole theorem
`CuspidalPairPoles.cuspidalPairPole` (Getz–Hahn, Theorem 11.7.1). See the paired Markdown
for the route and the sources.
-/

universe u uQ

namespace Langlands.Global

/-- **Getz–Hahn (2024), Lemma 11.8.1**, for actual cuspidal realizations trivial on the
split components of their centres: the finite pair data and archimedean parameters exist,
each completed pair L-function `Λ(s, π₀ × π_i)` exists as a meromorphic function on `ℂ`,
and the product of any family of them has at `s = 1` a pole of order the number of `i`
such that `π_i` is the contragredient of `π₀`. -/
theorem cuspidalIsobaricPoleOrder : CuspidalIsobaricPoleOrderStatement.{u, uQ} :=
  cuspidalIsobaricPoleOrderLandauReduction CuspidalPairPoles.cuspidalPairPole

end Langlands.Global
