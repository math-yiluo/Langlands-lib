# Proof of the scalar estimates by induction on quasi-automorphy

The theorem `quasiAutomorphicGrowth` proves `QuasiAutomorphicGrowthStatement`.
It carries out the endoscopic step of the growth lemma of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.4.1, pp. 1182–1183. It starts from the scalar estimates on the
automorphic spectrum, given as the hypothesis `AutomorphicBounds`. The
three conjuncts of the statement are proved by
`OppositeWeights.regularPair_prod` with `OppositeWeights.bounded_prod`,
then by `QuasiAutomorphic.hasBound`, and finally by a case analysis on
the weight block.

## Products and values at singularities

Let $D$ and $B_i$ be pairs of opposite weights whose positive Euler
polynomials satisfy $p_a=\prod_i p_{ia}$ at every place $a$.

`logRatio_sum` compares continuations. By `HasPartialL.prod`, the product
of the continuations of the factors is a continuation for the product
polynomials. By `HasPartialL.unique`, two continuations agree on every
punctured neighborhood. Applying this at $z$ and at $z+1$ gives the same
assertion for the normalizing ratios `weightRatio`. Every factor ratio is
nonzero meromorphic (`weightRatio_nonzero`). So on a small enough punctured
neighborhood every factor ratio is nonzero and differentiable. There the
logarithmic derivative of the product is the sum of the logarithmic
derivatives (`logDeriv_prod`). `conj_prod` gives the same factorization
for the coefficientwise conjugate polynomials of the opposite weights.

`OppositeWeights.regularPair_prod` applies `logRatio_sum` to the forward
continuations at $z$ and to the backward continuations at $-z$. It then
takes half the sum of the two identities, which is `pairedLogDeriv`. By
`OppositeWeights.regularPair_eq`, each `regularPair` agrees with the
paired logarithmic derivative on punctured neighborhoods. So $D$ and
$\sum_i B_i$ agree there. When $\operatorname{Re} z=0$, every summand
$B_i$ is analytic at $z$ by `OppositeWeights.regularPair_analytic`, so the
sum is analytic at $z$. The regular pair of $D$ is in meromorphic normal
form (`OppositeWeights.regularPair_normal`), so the agreement on the
punctured neighborhood extends to the point $z$ itself. This gives
additivity everywhere on the imaginary axis, including at removable
singularities.

`OppositeWeights.bounded_prod` rewrites the function on the axis as a
finite sum and takes the maximum (`Finset.sup`) of the integrability
orders of the summands. Integrability for a smaller order implies it for
a larger one. `OppositeWeights.hasBound_prod` builds a pair with
prescribed product polynomials by multiplying the continuations of the
factors. The slope of a pair enters neither `regularPair` nor `Bounded`,
so the constructed pair is given slope $1$. The one-factor case
`OppositeWeights.bounded_congr` transfers the bound to any pair with the
same Euler polynomials, even with different continuations.

## The three cases of quasi-automorphy

`QuasiAutomorphic.hasBound` inducts on `QuasiAutomorphic`.

- In the automorphic case the bound is the hypothesis `AutomorphicBounds`.
- For a change of representatives (`change_rep`), the pair is
  $y_v=g\,x_v\,g^{-1}$ with $g$ in the dual group. Conjugation by $g$
  preserves the adjoint weight space. This is `stable`: elements of the
  L-group normalize the ambient group `AdjointTest.G` and commute with the
  twist-fixed central elements that define the weight. Conjugation by $g$
  (`dualActionOnWeight`) intertwines the two Frobenius actions. Conjugate endomorphisms have
  equal Euler polynomials (`euler_equiv`, from `eulerPolynomial_conj`). So
  the same pair of continuations and the same bound serve for $y$.
- For a transfer, `adjointLFactorization` writes the adjoint Euler
  polynomial as a finite product over the nonzero translated centralizer
  pieces. `adjointWeightDecomposition` identifies these pieces with the
  pieces `AdjointTest.centralizer`. For each piece, `Compatible` provides
  the cocycle condition and an adjoint test of the auxiliary model,
  related by `SphericalTransfer.Identifies`. The matched Frobenius
  families (`SphericalTransfer.Matches`) and this identification make the
  two actions correspond, so the two Euler polynomials are equal.
  `transfer_piece` therefore carries the bound from the induction
  hypothesis to the piece. `transfer_step` multiplies the resulting pairs
  with `OppositeWeights.hasBound_prod`.

## Weight blocks

For the last conjunct, the constant and absent blocks satisfy both
`GlobalParameter.Adjoint` and `WeightBlock.ScalarBounds` trivially. For a
line block, `GlobalParameter.SupportedBy` gives, for each pair of the
block, an adjoint test in the collection with the pair's positive Euler
polynomials. Forgetting membership in the collection gives
`GlobalParameter.Adjoint`. The second conjunct, applied to the
quasi-automorphic family of the parameter, gives a pair with the same
Euler polynomials and a bound. `OppositeWeights.bounded_congr` transfers
this bound to the pair of the block, which is the scalar estimate of
`WeightBlock.ScalarBounds`.
