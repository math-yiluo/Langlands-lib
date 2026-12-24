# Compact types and elliptic trace support

`EllipticTraceSupportStatement` treats the elliptic coordinates in the forward bound of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1), p. 461. It concerns a single group, before comparison of spectral types across Levis.

Take an inner type real reductive group $G$ with maximal compact subgroup $K$, a topological twisted space with point $\delta$, and unitary $\omega$. Assume the adjoint action of $\delta$ intertwines the exponential with a Lie automorphism preserving the split centre and has finite order on the centre of $G$. Use `Tests.smooth` for compactly supported smooth functions in twisted group charts. Choose an elliptic section $s$ at trivial fixed split central character, indexed by $I$.

`NormalizerLift.inducedCompact` restricts the ordinary normalized induction to $K$. Its inducing representation is the restriction of the lift to the zero Levi of the chosen parabolic pair, with an arbitrary complex exponent. For any finite set $\Omega$ of compact types there is a finite $F\subset I$ such that outside $F$ none of these types occurs in this model, for any parabolic pair with the specified Levi and any exponent.

The same $F$ bounds the rows of a Paley–Wiener transform $\Phi$ under the following expansion hypothesis. At index $i$ and each imaginary parameter, evaluation of $\Phi$ as a function of the test belongs to the complex span of `IsTraceOf` characters. Their ordinary compact actions embed into the above models at $s(i)$. Both the model and the height twist may vary with the summand. For every test in the sum of the **left** isotypic parts for $\Omega$, each entire row outside $F$ vanishes. This holds uniformly over the left invariant Borel measure, the size function, the dimension of the parameter space and all transforms satisfying the expansion hypothesis.

The assertion uses compact detection, the vanishing of height on compact groups and uniqueness of entire continuation from the imaginary axis. It does not assert existence of a Paley–Wiener isomorphism.
