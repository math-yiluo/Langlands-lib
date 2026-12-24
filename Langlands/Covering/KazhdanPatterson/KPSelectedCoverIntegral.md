# Integration of the selected covering tests

Work with KP trace cover data of rank $r+1$ and parameter $c$, a nonempty
finite set $V$ with tame complement, and splitting data at $V$.
`KPTraceCoverData.selectedCoverMass` is the scale of `selectedCoverProduct`
for the product of the selected local Haar measures and probability Haar on
the outside lifted levels, relative to the finite cover Haar measure $\eta$.
`selectedCoverMass_pos` proves strict positivity by the scale theorem for
proper product maps with open image.

On the full automorphic quotient, `selectedTailAction` acts by the product of
the outside lifted levels. Its fixed projection equals the outside projection
in `fullTraceTest`. Indeed, the tail coordinates belong to the outside level,
and every outside element has the same image as its tail since the finite map
discards all infinite coordinates. This adapts the projection argument in
`KPLabelConvolutionProof` to the full space.

For anti-genuine Schwartz–Bruhat tests $u_v$ at the selected places, write $f$
for `finiteCoverTensor` with inverse coefficient character and factors
`selectedCoverFactors`. The product pullback and `compactPullback` from
`KPLabelConvolutionProof` give continuity and compact support in
`selectedCover_regular`. The selected single coordinates act by the given
finite embeddings. Thus `kpJointOpenProduct.test_product` evaluates the
ordered product of local operators on outside invariants with the scale above.

Suppose $r>0$ and Mezo's first assumption holds. Let $R$ be the action by
right translations for a finite right-invariant quotient measure, $s$ the
infinite section `traceInfiniteMap`, $g$ a smooth compact archimedean kernel,
and $\beta$ its Haar measure. For every vector $x$, `fullTraceTest_finite`
gives

$$
  T x = \operatorname{selectedCoverMass}\,
  \int f(y) R(y)\left(\int g(a) R(s(a)) x\,d\beta(a)\right)d\eta(y),
$$

where $T$ is `fullTraceTest`. The infinite section commutes with the finite
cover, so its integrated action commutes with the outside fixed projection.
Moving the projection to the input of the local product allows the preceding
finite integration formula to apply.
