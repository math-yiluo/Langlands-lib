# The discriminant bounds finite flat modifications

Consider $Z\xrightarrow{\xi}Y\xrightarrow{q}X\xrightarrow{p}S$ with $p$ smooth, $q$ and $\xi$ finite, and the composite $Z\to X$ flat and locally of finite presentation. Suppose that $q$ has discriminant ideal sheaf $I$, and that $\xi$ is an isomorphism over an open $U$ containing the preimage of an open $W$ in $X$ which contains a same-fibre generization of each point of $X$. Then `IsDiscriminantSheaf.localBound` proves the local inclusion and denominator bound with denominator $I\mathcal O_Y$.

Choose affine opens of $X$ on which the discriminant is given by a basis. Write $R\to B\to C$ for the corresponding maps on functions. Finiteness and finite presentation of $C$ as an algebra give finite presentation as an $R$-module. By flatness it is projective.

For a scalar $r$ whose principal open lies in $W$, the map $B\to C$ becomes bijective after inverting $r$. Indeed the preimage of that principal open in $Y$ is a principal open in the chart for $B$, and the map on sections there is an isomorphism by restriction from $U$. The description of this map by `IsAffineOpen.appLE_eq_away_map` and the kernel and image criteria for a map of localizations give `IsIsoAfterInverting`. This says every kernel element is killed by some power of the scalar, and every target element has a multiple by some power in the image.

The principal opens under consideration detect equality by `separatingScalars_of_dense`. Thus `SeparatingScalars.discr_bound` gives injectivity of $B\to C$ and the bound by the basis discriminant. Its image in $B$ generates the required denominator ideal.

If $q$ is also flat and locally of finite presentation and $I$ defines a finite relative effective Cartier divisor locally of finite presentation over $S$, then `IsDiscriminantSheaf.admissible` gives admissibility. Pullback of that divisor to $Z$ along the flat composite provides the relative Cartier condition for `HasLocalBound.admissible`.
