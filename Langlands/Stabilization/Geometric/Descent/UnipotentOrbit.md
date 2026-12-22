# A rational orbit in the unipotent distribution space

Arthur, *A stable trace formula I*, §1, pp. 15–19, gives the conventions
for admissibility and the orbital basis. The unipotent space in *A stable
trace formula II*, §1, p. 16, allows arbitrary linear combinations in that
space. Here we construct a single element with the normalization fixed by
the supplied distribution basis.

For a global $K$-group and central character, take a rational point in a
component, unipotent there and at the places of a finite $S$ containing
the infinite places. Assume it is bounded outside $S$. Then
`RationalOrbit.ofUnipotent` uses the identity as semisimple part over
the number field and at each place of $S$. It is bounded at the other
places by the integral subgroups. The central embedding is injective at
all places because it is a closed embedding. A central translation fixing
the conjugacy class of the identity must therefore be trivial, so the
character condition holds for every central character.

For any rational orbit with semisimple representative one, the adjoint
endomorphism minus the identity is zero. Its characteristic polynomial
is a power of $X$, with lowest nonzero coefficient one. Hence the index
is admissible by `admissibleΓ_iff_unit`. It belongs to `Γunip`, so its
invariant distribution defines `unipotentDistribution` in `Dunip`.
The underlying functional is the corresponding value of `invariantUnip`
and is nonzero by linear independence of the basis.
