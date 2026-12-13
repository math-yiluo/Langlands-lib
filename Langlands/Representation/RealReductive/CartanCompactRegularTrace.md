# Weyl numerator bounds over compact sets

Let $G$ be a connected linear real reductive group with $G^0=G$, where $G^0$ denotes `R.zeroGroup`. Let $D$ be an invariant eigendistribution with smooth Haar representative $\theta$ on the regular locus. `exists_bound_on_compact_of_eigendistribution` bounds
$$
  |D_G(g)|^{1/2}|\theta(g)|
$$
on the regular part of each compact set, where $D_G$ is the first nonzero shifted adjoint characteristic coefficient at a regular point. Taking a compact neighborhood at each point gives `HasLocallyBoundedWeylNumerator`. The estimate allows dependence on the compact set. It is a local precursor of the global estimate for limits of discrete series in A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), printed p. 462. It uses no global trace formula across the singular set.

The proof uses `boundarylessExponential_eq_exp` from [ExponentialComparison](ExponentialComparison.md) to identify the intrinsic and ambient exponentials.

For a Cartan subalgebra choose $Y$ in it such that $\exp Y$ is regular and its fixed Lie algebra equals that Cartan. The logarithm of a Cartan subgroup element sufficiently near one is fixed by the adjoint action of $\exp Y$. Indeed, both the logarithm and its adjoint translate are in the domain of injectivity of the exponential and have the same exponential. Left translation gives small relative logarithms at every point of the subgroup. In tangent coordinates the fixed algebra at $\exp Y$ is toral of full rank. Thus the exponential bound from `CartanExponentialRegularTrace` applies, including at a singular base point.

For each θ-stable Cartan subgroup, `CartanConjugateCompact` places all its elements conjugate into a fixed compact set in a compact subset of that subgroup. Compactness combines the neighborhood bounds there. Finitely many such subgroups meet all regular conjugacy classes by `ThetaStableCartanPolynomialBound`. The representative and discriminant are conjugation invariant on the regular locus, so the sum of the finitely many nonnegative bounds works on the original compact set.
