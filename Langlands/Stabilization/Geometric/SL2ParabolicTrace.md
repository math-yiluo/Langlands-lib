# The invariant parabolic difference for split $SL_2$

This is a rank-one application of Arthur, *A stable trace formula III*,
§2, pp. 22–24, and Corollary 3.3(a), p. 41. The geometric data in
`SL2ParabolicData` identify the single proper standard Levi with the
diagonal torus by a commuting square of isomorphisms of group schemes.
Both groups have a single component. The central torus is trivial on all
test schemes, so its adelic points form a singleton and `trivialCharacter`
gives the trivial character. The assumptions identifying the Weyl orders
are the normalizer quotient conventions of Arthur, *On the transfer of
distributions: weighted orbital integrals*, §1, p. 10, applied to the
diagonal subgroup in $SL_2(F)$ and to the full subgroup in the torus.

## Places, order and coefficients

Restriction of rational characters reverses composition. Its real dual
therefore maps the kernel for one pair to the kernel for the other pair
along a commutative square. `relativeHeightEquiv` uses the inverse square
to obtain a linear equivalence. Base change of the square intertwines the
two projection maps, proving `projectRelative_bijective_congr`. Applying
this to the diagonal inclusion, `places` deduces from `SL2GeometricFactor`
that the allowed places are precisely the finite members of $V$. From the
same input and the trivial internal Weyl group, `weylRatio` gives $1/2$.

The split torus is its own Borel subgroup, also over an algebraic closure.
Indeed a larger closed subgroup through which the identity factors must
be isomorphic to it, since the closed inclusion is a monomorphism with a
section. This proves quasi-splitness, and `coefficients` obtains
$a^{M,\mathcal E}=a^M$ by changing coordinates back from the residual
term and adding the proper term in the coefficient definitions.

## Splitting and trace

Use the root set $\{2,-2\}$ on the real line. Its only Levi spaces are
the central space and the full line, by testing the defining root
hyperplanes at zero and at nonzero points. Hence two binary splitting
tables with the same ordinary values agree at every proper Levi space.
The lemma `difference` applies `SplittingTable.difference` to the two
tables at one basis index. Archimedean comparison removes the infinite
places and the local formula identifies the remaining sum with the
epsilon transform. This step precedes summation over the basis and needs
no exchange of the place and basis sums.

For two-place cuspidal spaces $C$ and local vanishing spaces $J$,
`SL2ParabolicData.sub_par_trace` gives
\[
 I_{\rm par}^{\mathcal E}(t)-I_{\rm par}(t)
    =\tfrac12\widehat I^M(\varepsilon_M(t)),\qquad
 t\in\mathcal H_M^0,
\]
where the last space is `twoPlaceZero p C Set.univ J`. On a generating
product the unique proper Levi gives a single summand, and the preceding
pointwise identity applies inside the coefficient sum. `LocalLifts`
provides the representative and the torus trace expansion has an empty
proper Levi index. The resulting equality extends by linearity, using
`ProductEvaluation.twoPlaceZero_eq` to identify the generating products
of the intersection.

The result is conditional on `SL2GeometricFactor`, the identification of
the parabolic data, support of the parabolic sums, the product and local
lift hypotheses, the binary laws and comparisons in `Binary`, and the
torus and geometric expansion hypotheses. The construction does not
supply the analytic distributions or their singular splitting formulas.
