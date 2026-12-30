# The geometric difference at a decomposed test

`GeometricComparison.Statement` gives the comparison of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.2,
pp. 1228–1229, for specified geometric expansions. It treats a rational
component, with one regular support place and two places of relative
cuspidality among the finite places. Infinite places participate in the
mixed tensor and the splitting formulas. The assertion is conditional on
the coefficient, descent and realization hypotheses below.

## The three expressions

Use a number field, twisted adelic spaces $D,E$ on $G,M$, and a proper
Levi map $R$ as in `AdelicInduction`. The geometric expressions in this
chart are

* `Expansion.ordinary`, the ambient invariant class sum and the sums of
  ordinary weighted terms on proper Levi spaces, with Weyl weights,
* `Triplets.endoscopic`, the sum over the first presentation of VI.6.11,
  pp. 745–746, with `mwCoefficient` on the endoscopic data and the
  corresponding Levi orbit sums,
* `CuspidalInsertion.Side.geometric` on $\tilde M$, with the selected
  coefficient input, test coordinate $t$ and the mixed tensor
  $h^f_V$ of `MixedDescent.Infinity.h`.

For these expressions the conclusion is
$$
 I^{\tilde G}_{\rm geo}-I^{\tilde G,\mathcal E}_{\rm geo}
 = x I^{\tilde M}_{\rm geo},\qquad
 x=-|\operatorname{Norm}_{G(F)}(\tilde M)/M(F)|^{-1}\ne0.
$$
The sign uses epsilon equal to endoscopic minus ordinary in the local
insertion identity. The order is computed with `LeviSpace.weyl` as in
X.2, p. 1148. In particular it depends only on the selected space.
The lemma on p. 1228 leaves the nonzero scalar unnamed.

## Geometric data and compatibilities

* `Expansion.Represents` uses `Decomposed` with the unit outside $V$.
  The finite factors have Schwartz–Bruhat representatives with the
  prescribed classes. The infinite factors use injective linear function
  coordinates on the input test spaces. `Applicable` requires regular
  support at a finite place and two places of relative cuspidality.
  The vanishing near exceptional elements is used through its consequence
  `exceptional` on every orbital value of the exceptional classes.
* `Triplets.DescentData` supplies the hypotheses of
  `Descent.GeometricRearrangementStatement` in the two presentations,
  including the comparisons of the relevant Levi terms, vanishing data
  elsewhere and the index identities. The orbit values are constant on
  the semi-standard representatives in each orbit. On the invariant side
  `none` is the full group, with full Weyl subgroup. The `some j` enumerate
  proper spaces up to rational transport of the twisted spaces. The
  bijection `weyl` identifies the quotient of the stabilizer by the Levi
  Weyl group with the set of rational self-transporter cosets. This is the
  change from semi-standard weights to representative weights in X.2.
* `Triplets.Reads` identifies stable classes by a bijection and the
  coefficient spaces by a linear equivalence. In these coordinates the
  class distributions of VI.6.11 are `System.AE` of VI.5.4 and the form
  there is the endoscopic weighted form, or evaluation on the ambient test
  for the full group. The ambient `Spectral.Theorem.GeometricSide` includes
  the reduction away from exceptional classes used in X.7.2 after VII.3.3.
  `OrbitalCoefficientsStatement` expands the remaining terms into orbital
  values in common coordinates.
* `RegularOrbit.Levi.Proper` includes transfer of the proper coefficients
  by geometric induction, invariant support and compactness hypotheses.
  `Removed` and `Selected` specify which rational coefficient rows occur
  and how the local splitting formulas of X.7.2 act there. The selected
  embedding and origin agree with $R$. The ordinary test coordinate $t$
  realizes the mixed tensor on the indicated rows, with the zero rows
  vanishing there as well. This does not require the entire almost compact
  tensor to have a compact representative.
* `FiniteDescent.Realized`, `Infinity.Links` and `RegularOrbit.Inputs`
  give the local hypotheses for the mixed comparison, including the real
  and nonarchimedean insertion steps. On the selected Levi itself,
  `CuspidalInsertion.At` at two different finite places and `Side.Splits`
  supply the two vanishing tests and the splitting of its proper terms.

The conclusion includes uniqueness of the archimedean evaluations,
finiteness of the first endoscopic index and finite support for the
ambient invariant terms, both proper families and the selected unweighted
terms. These finiteness assertions give content to the `finsum` formulas.
Construction of the input expansions for a given adelic test, the passage
to regular rows and the exceptional support implication remain external to
this comparison. The statement does not supply the other rational components
of a $K$-space.
