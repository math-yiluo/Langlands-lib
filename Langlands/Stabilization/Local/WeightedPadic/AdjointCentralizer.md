# Derived dimension and regularity in a semisimple centralizer

Let \(x\) have nonnilpotent adjoint endomorphism and let \(s\) be its semisimple component constructed by `Lie.semisimpleKernel`. Write \(j:H\to G\) for the subgroup representing its element centralizer and \(i=dj\).

`semisimple_proper` transports powers of the adjoint endomorphism to finite coordinates. The result on semisimple Jordan centralizers then gives a proper tangent centralizer. A maximal torus chart for \(s\) and `centralizer_of_toral` show that \(H\) is connected reductive. The tangent image is the kernel of \(\operatorname{ad}s\), hence contains the center of the ambient Lie algebra. `smaller` restricts the injective Lie map to derived ideals. Surjectivity there would put both factors of `Datum.split` in the image, contradicting properness. Finite dimensionality gives strict decrease of derived dimension.

## Regular elements

Suppose \(y\) is regular in the Lie algebra of \(H\) and its centralizer is represented by a maximal torus \(T\). Since \(s\) centralizes itself it lifts through \(i\). The lift commutes with \(y\) by injectivity of \(i\), so it comes from the Lie algebra of \(T\). Every torus in \(G\) containing this copy of \(T\) therefore centralizes \(s\) and factors through \(H\). Maximality inside \(H\) proves maximality inside \(G\). This is the torus factorization argument of `GroupScheme.Lie.ElementCentralizerTorus` applied to the full centralizer.

`regular_up` assumes that every rational stabilizer element of \(i(y)\) comes from \(H\). Equivariance and injectivity lift these elements to the abelian stabilizer of \(y\). The vector \(i(y)\) comes from the preceding maximal torus, and `AbelianToral.regular` applies.

## Transversality

For commuting \(a,b\), suppose \(\ker\operatorname{ad}b\subseteq\ker\operatorname{ad}a\) and the kernel and range of \(\operatorname{ad}a\) are disjoint. The range of \(\operatorname{ad}a\) is stable under \(\operatorname{ad}b\) by Jacobi. The restriction is injective, hence onto. Thus \(\operatorname{im}\operatorname{ad}b+\ker\operatorname{ad}a\) is the full space by rank-nullity. This gives the surjectivity used for openness of the slice.
