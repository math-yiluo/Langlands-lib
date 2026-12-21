# Spherical multipliers and decomposition by Hecke classes

Arthur, *The Endoscopic Classification of Representations*, §3.3, pp. 138–140, decomposes a distribution at a fixed spectral radius by unramified families, then by their equivalence classes. `HeckeDescentStatement` isolates the passage from finite levels to the full Hecke space in (3.3.1)–(3.3.4), including the uniqueness used on p. 142. The argument applies separately at each radius. The distribution `I` is a complex linear form on `D.space`.

## Spherical tests and the level expansion

All infinite places are implicit in the excluded set. A `BasisTest` away from the finite set $S$ gives a place $v$, a double coset $K_v g K_v$ and representatives for its right $K_v$-orbits. With $K_v$ of volume one, left convolution in the chart $y\theta$ sends $f$ to
$$
 y \longmapsto \sum_{x K_v\subset K_v g K_v} f(x_v^{-1} y),
$$
where $x_v$ is supported at $v$. The value of its Satake transform at a family $c$ is `U.eval` at $c_v$ and $g$. A `SphericalTest` presents a linear combination of words in such tests. `convolve` composes the operators in each word and `transform` multiplies the corresponding values as in (3.3.2). The empty word is the identity. Using presentations allows arbitrary sums and products without choosing a basis for the entire outside algebra.

`LevelParts` assigns a linear map to each $S$, with values in finitely supported functions on `U.CAAt D S`. Only levels containing $V$ are constrained. `ExpandsAt V I P` requires $V$ to contain the bad places, the sum of the components to be $I$ on `D.atLevel U.K S`, and one finite support bound at each fixed level for all tests of any fixed Hecke bound (cf. §3.1, p. 129). It requires the convolution to belong to that level and every component to transform by the corresponding character as in (3.3.3). These are input properties of the level expansion. For the trace formula the additional `AutomorphicAt` input restricts the support to `CAutAt`, including the triplet condition. A stable distribution can use the larger compatible label set without this last input.

## Descent

Assume `HeckeLevelsStatement` and compatibility of the levels with the finite compact subgroup of `D`. The statement draws the following conclusions.

* `Coherent` says that enlarging $S$ adds the coefficients with the same restricted family. At a common admissible level, any two expansions of $I$ agree, even when their initial excluded sets differ.
* There is a unique linear `ClassParts` expansion `A` satisfying `Expands V I P A`. Its coefficients sum to $I$, have uniformly finite support for each Hecke bound, and are obtained at every admissible level by adding coefficients with the same `classOf`, as in (3.3.4). Both regroupings use `Finsupp.mapDomain`, so distinct labels may coalesce.
* `AutomorphicAt` implies `AutomorphicSupport` for this expansion. Thus the coefficients of the trace formula on the enlarged index set vanish off `CAut`.

The mathematical reason for uniqueness is finite interpolation. For each pair of distinct families in the union of the supports on one test, some local double coset separates them by `U.separates`. Products of affine combinations of those tests single out each coefficient. Restriction leaves all surviving eigenvalues unchanged, so the same argument gives coherence. Passing to eventual equality makes the resulting class sum independent of the level by comparison at a common enlargement. Uniform exhaustion by levels lets one use a single such level for all tests of a fixed bound.
