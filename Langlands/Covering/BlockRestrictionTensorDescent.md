# Descent of tensor products of genuine block functions

`Langlands.Covering.GenuineAutomorphic.blockRestrictionTensorDescent` proves
`BlockRestrictionTensorDescentStatement` from
`Langlands.Covering.GlobalMetaplecticTensorProductStatements` at all three universe levels.
It factors each function in `blockRestrictionTensor` through `coveredBlockProduct`.

The proof first applies each Levi coordinate homomorphism to the ordered product. In
coordinate \(i\), the \(i\)-th factor contributes its block projection and every other
factor contributes \(1\), by `coveredLeviCoordinates_coveredBlock`. Thus two tuples \(h\)
and \(h'\) in the same fibre have equal projections in every block. The kernel hypothesis
then gives \(h_i=\iota(a_i)h'_i\) for each \(i\). Induction on the ordered list of factors moves
the central coefficients to the front, preserving the order of the block factors. Cancelling
the ordered product of \(h'\) and using injectivity of \(\iota\) gives \(a_1\cdots a_k=1\).

On a product of restricted genuine functions, each block value changes by the scalar
\(\varepsilon(a_i)\). The product of these scalars is
\(\varepsilon(a_1\cdots a_k)=1\). Span induction extends equality on fibres to every
function in `blockRestrictionTensor`. The resulting function on the codomain of the ordered
product is obtained using `Function.factorsThrough_iff`, which extends the values on the image
to the whole codomain.

## Source

The central coefficient calculation implements the descent argument in S. Takeda,
*Metaplectic tensor products for automorphic representations of* \(\widetilde{\mathrm{GL}}(r)\),
Canad. J. Math. 68 (2016), 179–240, equation (5.1) and Proposition 5.2, pp. 215–216
(PDF pp. 37–38). The retained source is `takeda-2016-metaplectic-tensor-products-automorphic-gl`
with SHA-256 `59cd06c7d2136ebc1bae715cfaaed1522f7f27b69c105f07c22b77ab045d0372`.
[DOI 10.4153/CJM-2014-046-2](https://doi.org/10.4153/CJM-2014-046-2)
