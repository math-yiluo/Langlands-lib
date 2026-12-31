# Local components of quadratic determinant classes

For a nonsquare $d$ in a number field $K$, write $E=K(\sqrt d)$. The determinant labels of `Langlands.Stabilization.Elliptic.SL2.Determinant` form the group
$$Q=\mathbb A_K^\times/N_{E/K}\mathbb A_E^\times.$$
Principal idèles still give elements of this group. The quotient map `label` identifies the sign of a determinant class with `quadraticIdeleNormSign` on a representative. In `label_eq_one` the comparison between the two presentations of the norm uses the relative idèle base change equivalence.

`infiniteLabel` and `finiteLabel` insert a local unit at one place. Here a unit means a nonzero element of the completion. `OnePlaceNormKernel` identifies the kernel of each insertion into $Q$ with the norm group of the corresponding local tensor algebra.

The sign factors through idèle classes, so its kernel on a single component requires a further comparison. At infinity the proof uses the kernel of the arithmetic Artin map from `ArithmeticNormalization` and the one-place idèle-class norm criterion in `InfiniteLocalGlobalArtinCompatibility`. At a finite place `LocalGlobalArtinCompatibility.Factorization` identifies the restriction of the global Artin map with the chosen local Artin map and gives its local norm kernel. Passing to the arithmetic normalization by inversion preserves that kernel. Thus a one-place label has sign $+1$ exactly when it is trivial. The sign takes only the values $1,-1$. The one-place restriction matters since signs at different places can cancel.

The endomorphisms `infinitePart` and `finitePart` project a representative onto one component and insert it again. They descend to $Q$ because each component of an idèle norm is a local norm. The same sign test therefore applies to their images.

For an embedding of an index set into real places where the corresponding real radicands are nonsquares, `sign_at_real` gives sign $-1$ on the class of $-1$ at each selected place. The complex place constructed in `RealProductQuadraticHecke` lies above this real place. Galois conjugacy makes the chosen place above it complex as well, so the ramified infinite-place sign formula applies. There is no restriction on the other archimedean places.

These comparisons specialize the Library's reciprocity results to the determinant classes that index the elliptic $\mathrm{SL}_2$ orbital sums.
