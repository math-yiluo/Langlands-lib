# Step 2 of MW §I.8 (ii) for square-integrable blocks: the range equality

Module `Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentRange`.

This module states, as the proposition `SquareIntegrableSegmentRangeStatement`, the core of the
proof of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.8, Lemma (ii), printed
pp. 634–638 (PDF page = printed page − 603): the surjectivity of `N(ww', π', λ'(s))` onto the
image of the reversal. The file contains no proof. `SquareIntegrableSegmentRangeReductionStatement` (module
`SquareIntegrableSegmentRangeReduction`) is the implication to it from four other results of MW §I.

## The statement

The data are those of `SquareIntegrableSegmentDiagramStatement` (module `GenericSegmentInputs`):
irreducible unitarizable square-integrable blocks `π i` of `GL_{n i + 1}`, Speh blocks `J i`
(ranges of values of the reversal of `k i + 1` copies of `π i` at the exponents `k i/2 − j`), a
permutation `w'` of the segment positions, `π' = w'⁻¹ (segmentBlocks k π)`,
`λ'(t) = w'⁻¹ λ(t)` with `λ = segmentParameter k`, `ρ = w' π'`, `λ = w' λ'` and `w` the segment
reversal. `H₂` and `H₃` are the restricted normalized presentations of `N(w, ρ, ·)` along `λ`
and of `N(w w', π', ·)` along `λ'`.

At every `t` satisfying

- (a) `−1 < Re(λ'(t)_{j₁} − λ'(t)_{j₂})` for all `j₁ < j₂`, and
- (c) `−1 < Re(t_i − t_j)` for all `i < j`,

any values `A₂` of `H₂` and `A₃` of `H₃` at `t` have the same range: every `A₃ f` is some `A₂ h`
and every `A₂ h` is some `A₃ f`. The two target spaces are equal only after unfolding the segment
shapes, so the equality is stated pointwise with `inducedEval`, as in the conclusion of
`SquareIntegrableSegmentDiagramStatement`. MW prove this at `s = 0` under their condition (*);
here it is stated at every point satisfying (a) and (c).
