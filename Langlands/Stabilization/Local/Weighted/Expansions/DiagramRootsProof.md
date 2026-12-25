# Proof of the comparison of diagram roots

`diagramRoots` proves `DiagramRootsStatement`, the calculation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.8, pp. 292–293: assertion (1) and its proof on p. 293, which runs through
the four cases (a)–(d) defining $B$ in II.1.11, p. 226, and the injections
$\Sigma^{G'}(A_{M'},B)\to\Sigma^G(A_{\tilde M})$, $J'\mapsto J$ and
$U_{J'}\to U_J$ stated after it on p. 293.

## Normalization

A root $\alpha'$ of the centralizer is normalized as $\alpha'/B(\alpha')$, with
$B(\alpha')$ given by `DiagramRootTable.multiplier`. With a common positive
denominator $N$ divisible by every multiplier, `targetNumerators` records the
integral numerators $(N/B(\alpha'))\,\alpha'$ on the split cocharacters $y'_k$
and `sourceNumerators` records $N$ times the restricted ambient roots on the
split cocharacters $y_i$. Both germ spaces are the `rationalU` spaces of the
Library, which use the residue-normalized absolute value.

## The four rows

`DiagramRoots.restriction` proves the first conclusion. By
`DiagramAmbient.first`, the root of the row evaluated at $\pi(gz)$ is
`secondRootFactor * normFactor` times the root sum over the orbit of length
$d_0$ of the ambient root. Since $gz$ is fixed by the twist
(`DiagramCentersProof.g_fixed` and `DiagramCentersProof.twist_pow_fixed`),
every summand equals the restriction $r$ of the ambient root, so the value is
`normFactor` $\cdot\, d_0 \cdot$ `secondRootFactor` $\cdot\, r$, that is,
$B(\alpha')$ times `secondRootFactor` times $r$
(`DiagramRootTable.multiplier` is `normFactor` times $d_0$).

- In row (c), `typeTwoMinus`, the second factor is $2$. `DiagramRootCover.row`
  supplies an orbit representative that is multipliable because the row is not
  `typeOne`; by `DiagramRootOrbit.Multipliable` some ambient root restricts
  to $2r$, and that root is the required one.
- In the rows `typeOne`, `typeTwoPlus` and `typeThree` the second factor is
  $1$ and the ambient root of the table is the required one. In row (d) the
  table already uses the indivisible type 2 summand of the printed type 3 root.

## Transpose and isogeny

The hypotheses $M^tL=d$ and $L^tM=d$ on characters give, by `eval_torusMap`
and evaluation of a character supported at one coordinate, the power
identities `torusMap L (torusMap M a) = a ^ d` and its mirror on torus points
(the private lemma `comp`). On real characters, the transpose of $L$ composed
with the transpose of $M$ is multiplication by $d$: interchange the two finite
sums and apply the matrix identity. Since $d>0$, the real transpose
`pullReal M` is injective, and so is the integral transpose
`integralPull M`, whose real extension it is.

## Numerators

Evaluating `DiagramRoots.restriction` on $y_i$ and using
$\pi(g y_i)=\sum_k M_{ki} y'_k$ shows that `integralPull M` sends the vector of
values of the centralizer root on the $y'_k$ to $B(\alpha')$ times the vector of
values of the ambient restriction on the $y_i$. Multiplying by $N/B(\alpha')$
gives exactly $N$ times the ambient restriction, because $B(\alpha')$ divides
$N$ (`Nat.div_mul_cancel`). Injectivity keeps a nonzero numerator nonzero, so
`targetNumerators` is mapped into `sourceNumerators`.

## Classes and germs

`isogeny`, the proof of `IsogenyStatement`, applies to `torusMap M` and
`torusMap L` with the power identities above. Both maps are continuous since
each coordinate is a finite product of integral powers of coordinates. It
gives the linear equivalence of germ spaces by precomposition with
`torusMap M`. Applied to `integralPull M` and `pullReal M`, with the character
compatibility supplied by `eval_torusMap`, it gives injectivity on
sublattices, the map from length-$n$ classes for `targetNumerators` to those
for `sourceNumerators`, and the inclusion of the transported `rationalU` space
for the denominator $N$.
