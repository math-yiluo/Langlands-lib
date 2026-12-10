# The Langlands quotient image from tempered holomorphy

Module `Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageReduction`.

## Statement

`Langlands.NormalizedIntertwining.langlandsQuotientImage_of_temperedHolomorphy` proves
`LanglandsQuotientImageStatement` from `TemperedHolomorphyStatement`. The latter states
holomorphy and nonvanishing of `N(σ, π, ·)` for tempered blocks when
`Re(s_i - s_j) ≥ 0` on the inversions of `σ` (Mœglin–Waldspurger 1989, §I.1 (2)).

`Langlands.NormalizedIntertwining.strictLanglandsQuotientImage` proves
holomorphy and the irreducible head conclusion for strictly decreasing
real parts.

## Proof

Square-integrable blocks are tempered (`isTemperedModCenter_of_squareIntegrable` for every
Haar measure on the central quotient). For `w = Fin.revPerm`, the inversions are the pairs
`i < j`, where `Re(s_i - s_j) ≥ 0` because the real parts decrease. So
`TemperedHolomorphyStatement` gives holomorphy of `N(w, δ, ·)` at `s` and `A ≠ 0` for every
value `A`. With strictly decreasing real parts the corresponding differences are positive,
so `temperedStrictHolomorphy` supplies holomorphy and nonvanishing directly.
In both cases `nonzeroLongestIntertwinerImage` identifies the image of `A`
with the irreducible head of `I(δ, s)`.

## Sources

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.1 (2) and §I.2 (1), printed pp. 607–609. The argument for irreducibility combines the
GL form of Silberger's multiplicity comparison (`glRelativeRegularComparison`) with
Mœglin–Waldspurger's regrouping of equal real parts.
