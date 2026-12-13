# Full slice character numerators on regular segments

For $G$ with $^0G=G$, `RealReductiveGroup.fullSliceCharacterNumerator` is the following function of $x$ in a real Cartan $\mathfrak t$. Put $s_g(x)=g\,\operatorname{cartanSlice}(\mathfrak t,x)$ and let $j:G\to{}^0G$ be the inverse of `fullSliceEquiv`. With $\rho=C.\mathrm{rho}(X)$ it is
$$
  \exp(\rho_{\mathfrak t}(x))
  \prod_{i\in B.\mathrm{NegativeLetterIndex}}
  (1-\lambda_i(s_g(x)))\,\Theta(j(s_g(x))).
$$
Here $\rho_{\mathfrak t}$ is `cartanSliceRestrictForm` and $\lambda_i$ is `cartanSliceAdjointEigenvalue`, the diagonal coordinate of the adjoint in the sorted weight basis $B$. The definition packages the left side of `HasCartanSliceNumerator` in `RegularCartanNumerator` for the supplied character on the full slice.

## Uniform analytic extensions

`RealReductiveGroup.exists_analyticSpace_fullSliceCharacter` assumes inner type, $^0G=G$, a Haar measure on $^0G$, an irreducible unitary representation and a regular character function $\Theta$ for the trivial split character. Fix a Cartan, a real regular element $X$ of its complex slice Cartan, a sorted weight basis $B$ and a weight basis $C$. There is a finite-dimensional complex space of everywhere real analytic functions on $\mathfrak t$ with the following property. For each regular $g$ fixing $\mathfrak t$ pointwise under the adjoint, a single member agrees with the numerator at every $x$ for which $s_g(tx)$ is regular for all $0\le t\le1$. This includes singular infinitesimal characters. The conclusion concerns agreement along those segments only.

## Proof and origin

This is a consequence of the smooth trace and Cartan radial equations in `CartanSliceTraceExpansion` and the finite-dimensional construction in `CartanChamberAnalyticSpace`.

1. Transport the Haar measure to $G$. The split component lies in $^0G$ and intersects it trivially, so each compact manifold test is a test for the trivial split character. Its integrated operator after transport is the original integrated operator. Admissibility and the inner type scalar action on the Harish-Chandra module give an infinitesimal character. Apply `exists_regularTraceRepresentative_with_centralGerms` to obtain a smooth representative on the Harish-Chandra regular set with the central eigenfunction germs.
2. Restrict to the open regular set of $R$, contained in that Harish-Chandra regular set. The transported trace formula gives equality of the integrals of the representative and $\Theta\circ j$ against every test supported there. Both are continuous there, so `eqOn_of_test_integrals_eq` gives pointwise equality.
3. Use the root reflection group and `exists_cartanRadialSymbol_of_weylInvariant` to choose the common analytic space. At a fixed base point take the open preimage of the regular set under $s_g$. The translated slice adjoint calculation gives the initial twists, identified with $\lambda_i(g)$ by comparing the action on nonzero basis vectors. `cartanSliceAdjointEigenvalue_mul_cartanSlice` identifies the twists at the endpoint. The segment result and pointwise equality there give the formula above.
