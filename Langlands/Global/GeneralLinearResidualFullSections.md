# Joint local sections with full finite restrictions

`jointLocalSections_full` proves `JointLocalSectionsStatement` for every
section of the cuspidal pair $(T,T')$. It assumes irreducible admissible
components for the finite presentations of $T$ and the dual of $T'$, and
block models for their archimedean factors. The base point is trivial at
the places in the chosen finite set $S$ and at all infinite places. The
result is simultaneous in the local matrices at those places for each
fixed complex parameter. The two presentations supply the local source
spaces. The coefficients of the section may use the whole realizations.

The proof extends the semilocal argument of
`CuspidalPairEisensteinPadicSemilocalSection` to the whole restrictions.
`fullSeparatedSlice` applies the inverse of `fullSeparationEquiv` to the
normalized semilocal slice of the section, using `hasFiniteSliceSpan_whole`.
The complementary space contains the two archimedean multiplicity spaces.
The parabolic covariance of the separated function follows from the
covariance of the normalized slice, `fullSeparationEquiv_action` and the
Shahidi source action formula. Right invariance under open subgroups
passes through the same inverse equivalence. Finiteness of the local
double coset spaces then lets `exists_sum_tprod_sections` separate this
function as a finite sum of tensors of local functions with complementary
coefficients. The covariance and invariance of each local function make
it the evaluation of a smooth Shahidi source section. This gives
`exists_fullSemilocalSections`.

The assembly lemma
[`jointLocalSections_of_separation`](Factors/CuspidalPairEisensteinJointSeparation.md)
applies with both finite slices equal to `FiniteSlice.whole`. In particular the
joint expansion uses the same local evaluations and joint transport as
in `CuspidalPairEisensteinJointSections`.

For a presentation whose exceptional set is contained in $S$,
`hasIrreducibleAdmissibleComponents_of_finset` reduces its component
hypotheses to $S$ by transporting the unramified data at all other
places to the local components.
