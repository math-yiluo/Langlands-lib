# Semisimplicity under a twist on the level Levi

`BorelData.UnitarySemisimple` means that every unramified unitary inducing
character gives a semisimple principal series. `semisimple_of_twist`
extends this conclusion to an inducing character whose absolute value is
the restriction of the absolute value of a group character $\nu$ trivial
on the level and the unipotent radical.

Divide the inducing character by the restriction of $\nu$ to obtain a
unitary character. The linear map `twistEquiv` of `PrincipalSeriesLeviRestriction`
multiplies sections by $\nu$. With the source action twisted by $\nu$ it
is equivariant, as shown by `twistRepresentationEquiv`. The lattice of
subrepresentations is preserved by `twistSubrepresentationOrderIso`, so
complementedness and hence semisimplicity pass to the target.

The applications adapt the character computations of `SimilitudeLevelCharacter`
to semisimplicity. On the Levi defined by the level sets of an antidominant
parameter, the exponential formula for the norm of the inducing character
has constant coefficients within each block. Block determinants therefore
give its extension in absolute value. The character induced on the Levi also
includes the ratio of the two half moduli. For the full group this ratio is
the restriction of `leviHalfModulus` of the level Levi. Inside a standard
Levi one divides this character by the restriction of `leviHalfModulus` of
the ambient Levi. These factors and the determinant character are trivial
on the required subgroups. The resulting semisimplicity statements assume
`UnitarySemisimple` for the level Levi.
