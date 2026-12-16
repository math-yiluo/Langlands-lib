# Evaluation of a rational centralizer element in the local coordinates

`FrobeniusEvaluation` relates an element of $K[\gamma]$ to the result of
evaluating an expression for that element at a specified local element
$y$. Its rules pair $\gamma$ with $y$, take the natural images of central
scalars, and preserve addition and multiplication. Existence of a value
follows by induction on membership in the generated subalgebra. This
relation does not require an arbitrary $y$ to satisfy the minimal
polynomial of $\gamma$.

Suppose geometric conjugation carries the rational generator to the image
of $y$. The same conjugation carries every element of the generated field
to the image of its related value. This follows by induction on the rules,
using `pointConjugation_tensorScalar` on central scalars.

`RegularTripleOrbitalData.diagonalPoint` takes a rational centralizer
similitude to the diagonal subgroup of the two local factors. Surjectivity
follows by unpacking the subgroup images in `finiteOrbitDiagonal`.
`diagonalPoint_away` and `diagonalPoint_atP` identify each projection with
an evaluation of the underlying field unit from `centralizerUnit`.
The respective local arguments are the away entry and the ordered norm
of the twisted entry.

Indeed, `awayEquiv_spec` and `atPEquiv_spec` use the same conjugation for
the generator and each projected rational point at a given place.
The splitting of the finite adele group evaluates diagonal points at that
place, and `centralizerPoints_diagonal` identifies the resulting centralizer
inclusion. The preceding induction therefore proves equality after changing
coefficients. One descends by joint injectivity of all the geometric away
components, and at the distinguished prime by injectivity of extension to
the geometric field. This derives the two identities from the defining
conditions of `RegularTripleOrbitalData`.
