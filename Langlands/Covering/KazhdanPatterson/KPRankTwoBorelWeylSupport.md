# Support of the crossed Weyl coefficients for the ordinary Borel

`BorelDeterminantType` means that a section admits a normalized inducing
character which factors through the determinant of the embedded Levi via a
unitary character of the idèles. The inducing character satisfies all the
conditions of `IsInducingCharacter`, including continuity and triviality on
rational points and on the canonical split subgroup. The definition imposes
only the norm and factorization conditions directly on the idèle character.

For the empty standard index, two Weyl elements acting with opposite signs
on the real parameter line act differently on the parameter space. If the
two diagonal characters agree, their common value gives the desired
determinant factorization by `diagonalComponent_det`. Otherwise
`exists_distinct_weylCharacter` gives a norm-one element distinguishing the
two conjugated characters. This proves `exists_separating_element`.

For a square-integrable induced form with a Levi eigencharacter,
`borelWeyl_support` applies this separation and orthogonality of the Weyl
sections to the two standard expansions. Outside the determinant family
the crossed inner product vanishes at **every** pair of real line parameters,
in either order of the two signs.

`PoleLocal.of_support` extends a local estimate on a supporting subtype to
the entire index set. The values at zero and the Lipschitz majorant are
summable by splitting off the complement, where both are zero. This lets
one restrict the two local estimates in `borelAsymptotic` to determinant
types. No finiteness of that family is assumed or concluded.
