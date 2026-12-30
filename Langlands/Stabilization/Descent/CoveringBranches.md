# Local branch formulas and the stable product

MW VII.5.9, pp. 831–832, uses the formula of III.5.2(6) on the
simply connected cover and then takes its product over \(V\). The
identity near the neutral element involves a sum over relevant tuples
of double classes. Each tuple has weight
\[
  [I_{\eta[d_V]}(F_V):G_{\eta[d_V]}(F_V)]^{-1}
  \prod_{a\in V}\delta[d_a].
\]
`CoveringBranchesStatement` gives a conditional construction of
`DescentIndividual.Product.Laws` for this step.

## Local data and hypotheses

Use a finite nonempty set of places and the regular rows of
`CoveringChart`. Assume its single-product comparison and its decomposition
of tests of zero stable germ. Work in the strict range of the induction
of VI.5.6, pp. 698–699, with the correspondence below the given bound.
Assume the pullback of the stable form in chart measures is
\(\tau(\bar H)^{-1}SA^{\bar H}_{\rm unip}\), as on p. 832.

At each place identify the relevant classes with the branches of
`NonstandardBranchSum`. Use `NonstandardProductTransfer`'s local
indices \(n_a(d)\) whose product is the tuple degree. `Normalization`
identifies the given global coefficient with the reciprocal degree
and the transfer constant with the product of the local constants.
Assume `Factors.Orbital`. In particular the first Lie orbital integral
for a local auxiliary test agrees near zero with
\[
   \sum_d n_a(d)^{-1}\delta_a(d)\,SO_{i_a}(f_{a,d}),
\]
where \(f_{a,d}\) represents the transferred stable Lie germ. The
second-side equality in that hypothesis is unnecessary for this step.

`Realizes` expresses the source test and each pulled back branch test,
modulo zero stable group germs, as finite linear combinations using a
common list of auxiliary products and coefficients. For each term it
prescribes the local stable Lie germs of a product extension. This allows
choices of representatives independent of the local orbital formula.

## Conclusion

There is a single product model with the image filter of the chart,
its stable form, and the given pullback. All the factorizations of
`Product.Laws` hold, including the local weighted sum on a common
neighborhood for all terms and profiles. The inputs
`CoveringChartStatement`, `CoveringGermStatement` and
`NonstandardGermStatement` supply the changes of representatives and
support at the identity. The assertion leaves the geometric realization
of the expansions, the local transfer theorem and the pullback as inputs.
