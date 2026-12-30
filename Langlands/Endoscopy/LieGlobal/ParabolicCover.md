# A chamber cover for Lie tests avoiding parabolics

For a connected reductive \(G\) over a number field \(k\),
`AvoidsRationalParabolics` requires the following of a complex function \(f\)
on the adelic Lie algebra. Whenever \(g\in G(\mathbb A)^1\) and
\(X\in\mathfrak g(k)\) satisfy \(f(\operatorname{Ad}(g^{-1})X)\ne 0\),
the dual-number point of \(X\) lies outside each standard parabolic
obtained by omitting a simple root. This ranges over all maximal split tori,
generic cocharacters and choices of the omitted root.

`ParabolicCoverStatement` asserts that there are natural finite Lie coordinates,
a finite index type and nonnegative integer multiplicities for the coordinates
such that **every** function satisfying this avoidance condition has
`HasRootChamberCover` in these coordinates. In particular, the coordinates
and multiplicities can be chosen before the test. The cover concerns the
actual left rational quotient of the norm-one group.

The assertion is derived from the geometric part of J.-L. Waldspurger,
*Le lemme fondamental implique le transfert* (1997), §10.8, pp. 220–222.
The Siegel cover, condition (2) on the negative root components and compactness
of the factor to the right of the torus give the three ingredients.
The paper uses regular ellipticity to rule out the indicated parabolics.
This statement uses the exclusion directly and tests only nonzero values
at the indicated conjugates. It imposes no Schwartz condition and makes
no claim about integrability by itself.
