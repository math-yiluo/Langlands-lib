# The closed fibre of a cap class

Let $X=\operatorname{Spec} R$ be strictly henselian local with Noetherian underlying space, and let $t$ be its closed point. Fix an algebraically closed field $K$ of characteristic different from $\ell$ and a map $h\colon\operatorname{Spec} K\to X$. Suppose the coefficient fibre functor at $t$ is isomorphic to pullback along $h$ followed by evaluation at the terminal object over $K$. For the chosen geometric point of $t$ the comparison is given by the definition of `fiber`.

`ClosedCapClassStatement` asserts that every bounded constructible coefficient complex $H$ on $X$ has a bijection

$$
\operatorname{Hom}_{X}(\mathbf 1_X[1],H) \longrightarrow
\operatorname{Hom}_{K}(\mathbf 1_K[1],h^*H).
$$

The map is `pullCapClass`. It applies derived pullback and precomposes with the unit and shift identifications. Thus a class prescribed on the closed geometric fibre as a morphism from the shifted unit has a unique local lift with exactly that restriction.

This is the restriction map needed for the degree minus one generators in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.6.1, printed pp. 125–126. It makes explicit the distinction between a class represented by a shifted unit map and its evaluation as a vector in the ordinary stalk. No extension from a nonclosed point is claimed.
