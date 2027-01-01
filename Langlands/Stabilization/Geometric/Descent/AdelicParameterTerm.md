# Matched parameter contributions at a rational anchor

`Parameter.RationalTerm C x` gathers the inputs to `MatchedPair.rational` at a rational section $x$ of a component $C$. This is a way to sum the calculation of Arthur, *A stable trace formula II. Global descent formulas*, §6, over a family of descendant parameters. Each member can have its own presentation of the full centralizer, Hasse duality data, dual models, endoscopic triple $B$, selected ambient matches and unipotent index type. The definitions impose no assertion that a given family exhausts the geometric expansion.

The `ambient` contribution is `MatchedPair.row`, including the ambient Tamagawa ratio and both inverse orders. The reference contribution, using $I$ for the centralizer, is

$$
\tau(I)\tau(B.H)^{-1}\, |\operatorname{Out}(B.D)|^{-1}
  \theta\sum_u b(u)\delta(u).
$$

Here $b$ is `coeff`. On the rational classes in the adelic orbit, `value` multiplies `reference` by `HasseData.phase` evaluated at the locally trivial cocycle of this parameter. The hypothesis `Factors` says that the transfer factor of each selected match equals $\theta\delta(u)$ wherever $b(u)\ne 0$. The identity `sum_value` applies `MatchedPair.rational` under this hypothesis. The zero contribution from a parameter with no ambient lift is included by that theorem.

For `sum_family`, only finite support of the reference contributions over the family is assumed in addition to `Factors` for every parameter. A zero reference contribution forces each rational value to vanish, hence also its ambient sum. If the family is nonempty, the Hasse data of any one member give finiteness of the shared rational class type. Interchanging the finite sum over this type with the finitely supported parameter sum gives the stated equality. For an empty family both sides vanish without a finiteness assumption on the rational classes. All sums use `finsum`, and the result makes no independent finiteness claim for the individual unipotent sums.
