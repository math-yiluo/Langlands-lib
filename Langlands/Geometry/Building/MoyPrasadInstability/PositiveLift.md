# Lifting a positive-weight Moy–Prasad grade

An integral Lie vector decomposes into finitely many cocharacter weights.
The Laurent coefficient of each exponent in the orbit of the projected
reduction is the image of the corresponding integral weight under reduction
and projection. If the nonpositive Laurent coefficients vanish, those
integral weights contribute zero to the grade.
`exists_positive_lieMap_of_projected_laurent_coefficients` keeps the
positive weights and proves that their sum has the same grade. Compatibility
of the model action with generic conjugation places the generic Lie image of
that sum in the positive adjoint weight spaces of the generic cocharacter.

`exists_integral_cocharacter_comp_projection` first lifts a cocharacter
through the smooth connected unipotent radical over the perfect residue
field. Henselian lifting for a split source then lifts the cocharacter to
the smooth integral model. The composite of the lifted cocharacter's special
fibre with the quotient projection is the original cocharacter. These give
the lifting and weight-projection steps in the proof of Kaletha–Prasad,
Proposition 13.7.4(2), pp. 483–484.
