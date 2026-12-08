# Local normalizing ratios in the completed block-swap scalar

## Statements

`blockSwapLocalScalarProduct` multiplies the local normalizing ratios for the
two-block transposition. It includes the real and complex places and the finite
places of `S`. Each local ratio is the quotient of the numerator and denominator
used by the corresponding normalized intertwining family.

`blockSwapOmittedScalar_eq_localScalarProduct` identifies this product with
`D(s₀ − s₁ + 1) / (D(s₀ − s₁) E(s₀ − s₁))`. Here `D` is the product of reciprocal
local L-factors omitted from the partial pair and `E` is
`completedPairEpsilonProduct`: the product of the archimedean pair epsilon factors
over all real and complex places, with the specified additive data `aR`, `aC`, and
the finite epsilon factors of the pair choice at the places of `S`. It is the
product of the epsilon factors over all places whenever each finite epsilon factor
outside `S` equals `1`; the Lean statement concerns only the product over the
infinite places and `S`. The finite polynomial and epsilon entries for the inverted
pair `(0, 1)` are hypothesized to agree, at each place of `S`, with the
L-polynomial and epsilon entries of the finite pair factor choice. The archimedean
factors use the parameters of the first block and the dual parameters of the second.
This is a pointwise identity for the quotient formulas with totalized division.

`rankOneNormalizingScalar_meromorphicEq_partial_mul_localScalarProduct`
identifies the completed rank-one scalar as a meromorphic germ at each point.
It is the product of the partial L-function ratio and the local scalar product
at `(z, 0)`. The hypotheses fix one completed and partial pair: `S` contains the
exceptional sets of both cuspidal presentations; `Λ` is a meromorphic completed
L-function for the finite pair factors of the choice together with the specified
archimedean pair factors (first block, dual of the second block); `Lp` is the
partial pair L-function of the same two presentations outside `S`; and the finite
`(0, 1)` entries agree with the pair choice at the places of `S` as above. The
completed rank-one scalar is formed with the epsilon product `E` described above.

## Proof

The two-block transposition has the single inversion `(0, 1)`. Evaluating each
local normalizing numerator and denominator on this inversion expresses the
numerator in terms of the local reciprocal L-factor at `s₀ − s₁ + 1` and the
denominator in terms of the reciprocal L-factor and epsilon factor at `s₀ − s₁`.
`Finset.prod_div_distrib` and `Finset.prod_mul_distrib` group the numerators,
L-denominators and epsilon factors. The definitions of `omittedPairDenominator`
and `completedPairEpsilonProduct` give the first equality. The meromorphic germ
comparison then follows from `rankOneNormalizingScalar_meromorphicEq_of_completedPair`
and the analyticity of the completed epsilon product.

## Origin

The local normalizing factors used here are those of Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §I.1, printed p. 607
(`moeglin-waldspurger-1989-residual-spectrum`), where the normalizing factor `r` is
the product over inversions of the quotient of the L-factor at the unshifted
parameter by the L-factor at the unit shift and the epsilon factor, formed with the
contragredient of the second block, and the normalized operator is `N = r⁻¹M`.
Section II.1, printed pp. 643–644, forms the global normalization as the product of
these local normalizing factors. The identities here are a derived specialization
of the Library's real, complex and finite inversion formulas to the single
inversion of a two-block transposition, combined with the Library's definitions of
the completed pair factors.
