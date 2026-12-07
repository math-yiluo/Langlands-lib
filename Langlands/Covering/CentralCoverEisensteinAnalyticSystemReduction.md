# Local finiteness of the characterizing system on a covering

`Langlands.Covering.CentralCover.coverEisensteinAnalyticSystem_of_localFiniteness_of_domination`
proves `CoverEisensteinAnalyticSystemStatement` from `CoverLocalFinitenessStatement` and
`CoverEisensteinSystemDominationStatement`. The proof adapts the compactness argument of
`Langlands.Global.eisensteinAnalyticSystem_of_localFiniteness_of_domination`. Bernstein–Lapid
use Theorem 7.2 and domination by `Ξ_main` to obtain local finiteness of `Ξ_fnl` at the
end of the proof of Proposition 8.4. The reduction here also keeps the growth exponent
fixed over each bounded open coordinate set, as used in the Corollary of §8.6.

## Proof

Fix the input data and apply domination to obtain `R₀`. For a given coordinate isomorphism
and bounded open set `W`, take the resulting covering group data, admissible system
`Ξ_main` over all of `ℂⁿ`, compact finite level `L`, and lower bound `R₁`.

For every point `i` of the full coordinate space, local finiteness gives a neighbourhood
`Vᵢ` and threshold `Rᵢ`. The closure of `W` is compact by boundedness in `ℂⁿ`, so finitely
many `Vᵢ` cover that closure. The number `R = |R₁| + ∑ᵢ |Rᵢ|` over these indices bounds
each threshold and allows the use of both hypotheses with the same uniform-growth
space at `R` and `L`.

For `s₀ ∈ W`, choose one of the selected neighbourhoods containing its image under the
inclusion `W → ℂⁿ`. Pull the neighbourhood and its holomorphic family of injective maps
back along this holomorphic inclusion. The range at a parameter contains the main
system's solutions, so by domination it contains the characterizing system's solutions.
This proves `IsLocallyFiniteType`. Analyticity, regular-parameter uniqueness and the
automorphy of the solutions are the corresponding conclusions of domination.

## Source

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
J. Amer. Math. Soc. 37 (2024), 187–234. Literature ID
`bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`, SHA-256
`6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
See Theorem 7.2, p. 212, the end of the proof of Proposition 8.4, p. 224, and
the Corollary of §8.6, p. 226.
