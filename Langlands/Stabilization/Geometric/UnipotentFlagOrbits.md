# Reordering flags by Levi endoscopy

The proof of Arthur, *A stable trace formula I. General expansions*, §10,
pp. 139–140, applies Lemma 10.2 (p. 133) and the weighted fundamental lemma
in the form of Proposition 8.1 to pass from (10.12) towards (10.13).
`FlagOrbits` isolates the finite summation in that passage. It uses separate
hypotheses for counting and the integrals. No lower bound on the original
set of places is used in this summation argument.

* `orbit` labels product occurrences by a common index $b$, intended to
  record the Weyl orbit of the Levi datum and its stable product.
* `flag` labels flags by $(b,g)$, where $g$ indexes an overgroup of the
  Levi datum. Both maps have representatives over every label. Unlabelled
  occurrences must have vanishing integral or image in `Matches`. This
  accommodates extra ramified data and Levis with zero image.
* `Counts` says that the sum of flag weights over $(b,g)$ is the sum of
  product weights over $b$ times $\iota_b(g)$. This is the counting input
  after grouping by the above labels. Its formula uses neither coefficients
  nor orbital integrals.
* `IntegralLaw` requires the transferred integral at the product representative
  over $b$ to equal the sum of the stable integrals at the flag representatives
  over $(b,g)$ with weights $\iota_b(g)$.
* `Matches` requires agreement of each coefficient and each distribution
  with those of the product representative. The integrals must be constant
  within their respective fibres.

`sum_eq` groups both finite sums by their labels and eliminates the
unlabelled terms. It expands the transferred integral by `IntegralLaw` and
uses `Counts` separately for each overgroup.

`CoefficientCase.IdentityAuxiliaries.Reindexing` specializes these data to
the product terms and flags of `UnipotentProducts` and `UnipotentFlags`.
The matching condition is required when all sources are stable.
`block_eq_flags` applies the finite identity between `block_eq_products`
and `sum_flags`. Thus the invariant block equals the proper sum plus the
quasi-split contribution under the product laws, stable source conditions,
reindexing data and residual identities for the proper representatives.
The construction of orbit labels from root data and the counting and local
transfer inputs are outside this result.
