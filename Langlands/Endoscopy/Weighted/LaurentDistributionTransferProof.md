# Transposing orbital matching

The proof of [the regular distribution identity](LaurentDistributionTransfer.md)
separates the comparison of values from the construction of the map on
distributions. Write $j$ for the equivalence from the first regular
parameter space to the second and $c$ for `ρ.coefficient M`.

## The map of test quotients

`OrbitalGerm.matchingEquiv` embeds each orbital test quotient into complex
functions of a common parameter. The detection hypotheses give injectivity
by applying them to the difference of representatives. The two directions
of matching give the two inclusions between the images. Identify the
quotients through this common image, from the second quotient to the first.
Evaluation at any parameter is unchanged, which is the required formula for
the transpose on each orbital generator. Injectivity for the first quotient
gives uniqueness of the equivalence.

## The two choices of measures

`laurentDistributionTransfer` obtains the invariant directions from
`invariantLeviDirections`, using base preservation and the span of the
first Levi coroots from the simple coroot matching. The bound on the
residue characteristic, unramified families, and model inputs on their
diagrams allow the use of `pairedLaurentTransfer`. The proof passes in
`WeightedFacetIndependenceStatement` for each datum, together with
`OrdinaryKernelStatement` and `ToralIntegralStatement`. Under frame
invariance, specialize the assumed Laurent series integral identity to
the two families produced on the given diagrams.

The resulting measure systems give paired measures and the regular
identity everywhere along the graph of $j$. For the original families
the same implication gives $X(p)=cY(q)$ whenever `PairedAt M X Y p q`
holds, where $X(p)$ and $Y(q)$ denote the stable values. This second
conclusion is the one used for the forms on distributions.

A clearing exists by taking a product of denominators. `fixedOrbitIndex` and
`DualCenterData.latticeComparison` give the coefficient equality for every
clearing.

## Transposition on a regular span

Use the parameter equivalence to index both families of orbital generators
by the first parameter. Its surjectivity preserves detection for the second
family. Apply `OrbitalGerm.matchingEquiv` to obtain $T:E.Q\to D.Q$ with

$$T^*(D.\mathrm{eval}(\iota p))=E.\mathrm{eval}(\kappa(jp)).$$

Taking spans gives the image formula for any subset $U$ of the first
parameter space. On $U$ assume that the original measures are paired
and that the forms $S,S'$ have the stated stable values on the respective
generators. The pointwise equation and coefficient equality then give
$S=c(S'\circ T^*)$ on those generators. `LinearMap.eqOn_span` extends
this equality to their complex span.
