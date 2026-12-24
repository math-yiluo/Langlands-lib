# From automorphic to quasi-automorphic scalar estimates

`QuasiAutomorphicGrowthStatement` gives the endoscopic induction in the
growth lemma of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. II, X.4.1, pp. 1182–1183. It uses the factorization of the
adjoint partial $L$-functions on p. 1177 and the rank-one formula on
pp. 1178–1179. This supplies the input `WeightBlock.ScalarBounds` of
`UnramifiedGrowthStatement` and `GlobalCharacterStatement` on blocks in
a compatible collection of weights.

## Scalar coordinate

In `OppositeWeights` let $p_v$ be the Euler denominator of the positive
weight. Use its coefficientwise conjugate for the opposite weight.
Let $L,M$ be the continuations and let $r_L(z)=L(z)/L(z+1)$, with
$r_M$ defined in the same way. The scalar function is the regularized
symmetric derivative

$$
 h(z)=\frac12\left(\frac{r_L'}{r_L}(z)+\frac{r_M'}{r_M}(-z)\right).
$$

The logarithmic derivative of $r_M$ is evaluated at $-z$. The sign and half shift
are those of `PairedRatio` for the common scalar increment. The regular
value on the axis is specified by `OppositeWeights.regularPair`. The
predicate `Bounded` means that for some natural number $n$,
$h(ix)/(1+|x|)^n$ is Lebesgue integrable on the real line. The slope of
the root enters later in `RankOne`.

If $p_v=\prod_i p_{iv}$ for a finite family of such pairs, the first
conclusion is $h(z)=\sum_i h_i(z)$ everywhere on the imaginary axis,
including removable singularities. Thus bounds for the factors give a
bound for the product. This assertion concerns a common scalar coordinate.
It requires neither disjoint singular sets nor matching choices of values
for individual continuations at poles.

## Induction through endoscopic groups

Use `SphericalSystem` and the discrete occurrence predicate `Occurs` of
`QuasiAutomorphic`, with one number field and one omitted set. At a
finite place $v$ outside this set the argument of the Euler polynomial
is $(N v)^{-s}$. The positive polynomial for `AdjointTest.HasBound` is
that of the Frobenius action on the specified adjoint weight space.
`HasBound` includes the existence of both continuations.

The analytic input `AutomorphicBounds` is the single-group estimate for
individual pairs on the automorphic spectrum, as reduced to the untwisted
theory on p. 1182. This input from the analytic theory of the trace formula
includes the passage from estimates for sums to estimates for individual
pairs. The induction here starts with those individual estimates.
`Compatible` requires the identifications with weights of the auxiliary
model on all nonzero translated centralizer pieces and the cocycle
condition of the adjoint factorization.

The second assertion extends the bounds to all quasi-automorphic
characters for the same collection of tests. The last assertion applies
them to `GlobalParameter.SupportedBy`, which specifies the tests in a
weight block by their positive Euler polynomials. The block can carry
its own choices of continuations. The result identifies it as adjoint
and gives the scalar estimates for those choices.
