# Refined rational classes on all faces

In Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009),
§4.4, pp. 144–147, the passage to the simply connected cover refines
the original rational classes. The different weighted integrals in
the ensuing Levi expansion refer to the same refined elements.
This module gives the corresponding conditional construction of
`Unramified.ClassDescent` and several of the witnesses for its
`IntegralData`.

## Indexing the rows

Fix representatives in the common covering Levi and the simultaneous
measure comparisons of `CoverMeasures`. `Heights.Alignment` supplies
an `SCRefinement` for each twist, a bijection from its pairs of
original class and covering orbit to the common index set, and an
embedding of the projected Lie space into the common Levi Lie algebra.
It requires agreement with the chosen representatives there. It also
records the character and the twist multipliers.

`Measures.descent` uses the same bijection for every face. Composing
the given embedding with `Cell.lieEmbedding` yields the required point
equalities for the Levi rows. The transfer factors are supplied as a
family of complex numbers indexed by face and common representative.
No transfer identity is assumed in `Alignment` or proved by this
construction.

## Points and discriminants

Fix an original class, its Lie element $Y$ in the connected centralizer
and a projection $p$ to the covering Lie algebra. Assume agreement
of the Levi and ambient projections on the Levi orbit of the original
representative. For a covering orbit with transporter $g$, the
definition of `scOrbitPoint` uses $g^{-1}$. Equivariance of the
refinement projection therefore gives `projected_point`, identifying
the ambient image with $p(r(g)^{-1}\cdot Y)$, where $r$ maps the Levi
into the connected centralizer.

Write $f$ for the differential of the covering homomorphism into the
centralizer. Suppose $f$ is injective and $U-f(p(U))$ is central for
every $U$. This gives `SpansModuloCenter` and a central translation for
the particular conjugate $U=r(g)^{-1}\cdot Y$. Apply the first part of
`CentralProjection.lieFactors` to conjugation by $r(g)^{-1}$, then
take the square root of the normalized absolute value.
`projected_discriminant` thus compares the two Lie discriminant factors.
The prior comparison with the twisted group discriminant is separate.

## Evaluation

In characteristic zero, `eval_faces` applies `ToralOrbitClosedStatement`
to the full torus centralizer and nonzero discriminant of the common
representative. Using `adjoint_continuous` and `CellFaceStatement`
gives the integral faces for this representative. `class_faces`
chooses them simultaneously over the covering orbits of the fixed
original class. Their weights at every quotient representative are the
twisted weight pulled back along the covering map. Both statements
about closedness and cell descent remain explicit hypotheses.
