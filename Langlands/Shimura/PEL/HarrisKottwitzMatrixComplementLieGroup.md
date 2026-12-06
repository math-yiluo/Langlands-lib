# Lie and group comparisons for the matrix compact complement

The compact complement in Kottwitz's multiplier-one signature product is the
product of the definite unitary factors. The product occurs in Section 1 of
*On the λ-adic representations associated to some simple Shimura varieties*
(1992), printed p. 655.

`harrisMatrixComplementLieAction` combines the actions of the positive-definite
matrix Lie factors on a finite-dimensional complement subrepresentation of
the full compact-finite space. The Lie inclusion inserts zero at the
distinguished place and reverses the matrix indices at the other places.
The restriction to one place is `harrisMatrixCompactPlaceLieAction`.

`HarrisMatrixComplementGroupIntertwiningStatement` says that a linear
intertwiner of two such Lie actions also intertwines their complement
group actions. Each complement element lies on a real-form exponential.
On the finite-dimensional subrepresentations the ambient exponential
derivatives restrict to the given Lie operators. The one-parameter group law
shifts these derivative identities to every point of the curve. For each
linear functional, the difference between the two intertwining expressions
then satisfies a constant-coefficient linear differential equation in
finite-dimensional coordinates and vanishes at zero. Uniqueness forces the
difference to vanish.

The same uniqueness argument with functionals vanishing on a Lie-stable
subspace makes that subspace invariant under the complement. Thus an
irreducible complement subrepresentation has an irreducible complement Lie
action, as stated by `isIrreducibleLie_harrisMatrixComplement`.
