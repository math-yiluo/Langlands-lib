# Transport of a cone approximation with a change of Iwasawa height

This file contains no Prop-valued statement definition. It proves one theorem,
`HasConstantTermConeApproximation.rightTranslate`.

## Statement

Let `Q ⟶ G` be a parabolic and `K`, `K'` two compact subgroups of `G(𝔸)` that are
both Iwasawa for `Q`. Fix the Siegel data of `HasConstantTermConeApproximation`
(torus homomorphism `j`, matrix representation `rho`, set `C` of coordinates,
roots `J`, aperture `δ`, threshold `t`) and a subset `Ω` of `G(𝔸)`. The hypotheses
are the following.

- `rho` is a closed embedding.
- `s` is a point of `G(𝔸)`, and the function
  `heightDifference K K' s` on `G(𝔸)`, with values in the real dual of the
  characters of `Q`, takes only finitely many values: it is covered by an
  injective finite family `u`. This function compares the Iwasawa height of `K`
  at `g s` with the Iwasawa height of `K'` at `g`
  (`AdelicWeakApproximationHeightChange`).
- `f` is a family of functions on `G(𝔸)` indexed by the coordinates, with a cone
  approximation for the Iwasawa height of `K` on the translated set `Ω s`.

The conclusion: the right-translated family `x ↦ (g ↦ f x (g s))` has a cone
approximation for the Iwasawa height of `K'` on `Ω`, with the same `C`, `J`, `δ`
and `t`.

## Proof

`weakApproximationHeightChange` turns the basis functions and coefficients of the
given approximation into new ones, indexed by the pairs of an old index and a
value of the height difference: the new basis functions satisfy the shift law for
the height of `K'`, are continuous in the coordinate, have norms bounded by those
of the old basis functions at `g s`, and their weighted sum at `g` is the old sum
at `g s`. Hence the error bound at `g = z a w`, `w ∈ Ω`, is the given error bound
at `z a (w s)`, with the same rate. For the polynomial bound of the basis
functions, `exists_adelicLogHeight_mul_le` bounds the logarithmic height at `g s`
by a constant `A` times the height at `g`, so the constant `B` is replaced by
`|B| A^m`.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107:
the Iwasawa height enters the terms of the weak constant term through (4.1) and
(4.3), §4.1, p. 16, and Lemmas 5.1–5.3, §5.1, pp. 18–20, are stated for one fixed
maximal compact subgroup. The transport to another compact subgroup is not in the
source; it is derived here from the finite comparison of the two heights.
