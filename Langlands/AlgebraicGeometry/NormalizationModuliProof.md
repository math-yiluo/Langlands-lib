# Fine moduli of simultaneous normalizations of covers of curves

`Langlands.AlgebraicGeometry.normalizationModuli` proves `NormalizationModuliStatement`. Let $q:Y\to X$ be a finite flat surjection over a Noetherian scheme $A$, with $x:X\to A$ a smooth projective family of nonempty geometrically connected curves. Suppose $q$ is étale over an open of $X$ dense in every fibre of $x$. There is a separated, quasi-compact scheme locally of finite type over $A$ carrying a universal simultaneous normalization of $Y/A$. The universal property includes the uniqueness of the cartesian comparison map as well as of the parameter map, for arbitrary test schemes.

The proof uses the definition of simultaneous normalization in `Langlands.AlgebraicGeometry.SimultaneousNormalization` and constructs the moduli scheme by bounding the denominators of finite algebras.

## A single denominator

`existsUnique_discriminantDivisor` gives the discriminant ideal $D$ of $q$ on $X$. Smoothness and geometric connectedness give geometrically integral fibres. On each fibre the discriminant is a unit on the dense étale open. The divisor theorem gives relative effective Cartier divisors finite over $A$ for every positive power of $D$. By `IsDiscriminantDivisor.power` and `IsFiniteRelativeDivisor.cover`, the ideals $J=D\mathcal O_Y$ and $J^2$ cut out finite relative effective Cartier divisors locally of finite presentation over $A$. Here extension of ideals commutes with squaring.

## Why the bound works on every test scheme

`IsDiscriminantDivisor.admitsBound` takes an arbitrary $S\to A$ and an object $\xi:Z\to Y_S$ over $S$. The square `baseChange_square` identifies the induced $q':Y_S\to X_S$ as a pullback of $q$. In particular it is finite, flat, surjective and locally of finite presentation. The last property holds before pullback because $X$ is locally Noetherian. `IsGenericallyEtaleCurveCover.reducedCurveFamily` gives the reduced curve family hypothesis over $S$.

The composite $Z\to X_S$ is flat by `flat_of_simultaneous`. On each residue fibre birationality preserves generic points of components, and the flat cover carries them to the generic point of the integral curve. This gives torsion-free stalks over the local Dedekind domains of that curve. The fibrewise flatness criterion then applies because $Z$ is smooth over $S$.

The discriminant ideal and its divisor property pull back to $X_S$. We can now apply `IsDiscriminantSheaf.admissible_of_simultaneous`. The argument in `FullFibreOpen` removes the image under $q'$ of the complement of the open where $\xi$ is an isomorphism. The remaining open on $X_S$ is dense in every fibre. On suitable affine charts write $R\to B\to C$ for the two maps on functions and $d$ for a basis discriminant. The map $\xi$ is finite by `simultaneousNormalizationFibers`. The separation and trace arguments of `ScalarSeparation` and `DiscriminantBound` give an injection $B\hookrightarrow C$ with $dC\subseteq B$, including over nonreduced $S$.

The numerator $I=B\cap dC$ contains $dB$ and satisfies $I^2\subseteq dI$. Its quotient $B/I$ is flat over the parameter base because the composite $I\to B\to C$ has flat cokernel $C/dC$, so $I\to B$ stays injective after tensoring over the base. Finite generation gives local finite presentation as in `Admissible`. Commutativity of the pullback square identifies the denominator used here with $J_S$.

## The universal object

The map $Y\to A$ is proper and flat. With the divisor properties and the uniform bound established, `moduli_of_bound` gives the conclusion. Its construction parametrizes flat, locally finitely presented closed subschemes of the finite divisor defined by $J$. It imposes $I^2\subseteq JI$ as a closed condition and restricts to the open on which the blowup of the numerator is smooth over the parameter. The blowup realizes the bounded algebra, locally obtained by dividing $I$ by a generator of $J$. It is an isomorphism off the denominator, an open dense in each fibre. `IsBoundedMap.simultaneous` proves that this blowup over the open parameter scheme is a simultaneous normalization.

The bounded presentation pulls back along every change of parameters. Conversely, a normalization recovers its numerator, and that ideal determines the parameter map uniquely. For this map, `IsBoundedMap.existsUnique_pullback_iff` supplies the unique cartesian comparison. This is the uniqueness of the **pair** required by `NormalizationFamily.IsUniversal`.
