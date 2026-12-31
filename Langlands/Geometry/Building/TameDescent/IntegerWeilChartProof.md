# Transport of integer-valued apartments under Weil restriction

`Langlands.Geometry.Building.integerWeilChart` proves `IntegerWeilChartStatement`.
The proof compares the buildings directly by root valuations. It uses the
Weil transport of `WeilRestrictionCompatibility` over arbitrary fields and
adapts the calculation in `WeilRestrictionCentralizer` to the two specified
integer valuations. The comparison is motivated by Kaletha and Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §9.11, Proposition 9.11.1(1)
(pp. 385–386). The argument here starts with the two supplied apartments.

## Centralizer translations

Write $n=[l:k]$ and let $d>0$ be the factor on orders. Since the norm is
the product of the Galois conjugates, invariance of the upper order gives
$$
 d\,\operatorname{ord}_v(N_{l/k}x)=n\,\operatorname{ord}_w(x).
$$
For the centralizer $C$ downstairs and $Z$ upstairs, evaluation induces
`weilCentralizerMap` from $C_l$ to $Z$. Pull an upper character back by that
map and take the norm. The restriction of the resulting character to the
lower split torus is $n$ times the character corresponding to the upper
restriction. Indeed, evaluating on a lower split-torus point gives the norm
of an element from $k$, which is its $n$th power. The field $k$ is infinite,
so these evaluations determine the character.

Apply the preceding identities to the formula for centralizer translations
as negative character orders. After cancelling $n$, which is positive, the
upper translation is $d$ times the base change of the lower one. Bijectivity
of restriction evaluation in the upper centralizer datum allows this vector
identity to be checked on characters.

## Pullback and depth

Pull back each upper root valuation using `weilRootValuationTransport`,
dividing its values by $d$. The split-torus part of V 6 follows from the
order identity on $k^\times$. The translation comparison gives full V 6
for the lower centralizer. Thus the pulled-back apartment class agrees with
the supplied one by `IntegerValuation.IsOmegaCompatible.eq_of_isMaximalSplitTorus`
(KP Definition 6.1.2 and Proposition 6.2.6).

After this identification the affine and building equivalences are those
of `RootValuationTransport`. Its affine-functional comparison multiplies
transported values by $d$. Its `mem_filtration_iff` identifies the image of
each root filtration at $r$ with the corresponding one at $dr$. Taking the
suprema over the roots, using the root bijection in both directions, proves
the formula for `sharpFiltration` at every real depth.
