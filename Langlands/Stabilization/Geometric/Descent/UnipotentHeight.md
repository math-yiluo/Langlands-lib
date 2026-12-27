# Unipotent tuples in the central height domain

The comparison of the orbital terms in Arthur, *A stable trace formula I*, §1, pp. 18–19, (1.4), and *A stable trace formula II*, §1, pp. 11–13, (1.4), uses unipotent points in the domain of the test functions. This module gives an internal proof of the required height assertion for a tuple of local unipotent points. It does not require the tuple to come from a single rational point.

Over a field $K$ of characteristic zero, `Component.Unipotent.character_eq_one` takes a unipotent point $x$ and an algebraic character $\chi$. Applying `PolynomialPowers.of_map` to the identity immersion gives a point over $K[X]$ that specializes at each natural number $n$ to $x^n$. Its image under $\chi$ corresponds to a unit of $K[X]$, hence to a nonzero constant. By naturality the evaluations at $1$ and $0$ agree, giving $\chi(x)=\chi(1)=1$.

`ComponentLocalization.character_eq_one` applies this result after pulling back a global character to the completion, using the localization isomorphism on the source and the base change isomorphism of the multiplicative group on the target. Naturality of the comparison with coefficient points and of character evaluation then gives the same identity in the coefficient model of the completion.

Each local character norm is consequently one, so each insertion into the adeles has zero logarithmic height. `GlobalKGroup.height_unipotent` multiplies these identities in multiplicative notation. For a set containing all archimedean places, the component tuple comes from a unique global index. The neutral height belongs to the image of the real character dual of any central torus, proving `GlobalCentralTorus.unipotent_mem_domain`.

For a finite set of places containing all archimedean places, `GlobalCentralTorus.unipotentPoint` uses this membership to regard any placewise unipotent tuple as a point of the central height domain. Its underlying tuple is unchanged.
