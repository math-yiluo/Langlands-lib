# Separating an ordered induction by its residual summands

`initialOrdering` proves `InitialOrderingStatement`. It starts with the one
embedding, the sorted segments and the equality of composition multiplicities
in `InitialOrdering.Stages`. It leaves the segment list and its standard
parabolic unchanged.

The residual group has a cofinal system of compact open subgroups.
`admissibleUnitarySemisimplicity` therefore applies to the admissible
unitarizable residual representation. Its finite length gives a finite
splitting by `Tempered.nonempty_splitting_of_semisimple`.

For each occurrence, `residual_summands` chooses the class of the corresponding
smooth irreducible and identifies its fixed model with that summand. The
equivalence transports admissibility, the inclusion and the projection.
The retraction and orthogonality identities survive the transport, and
the sum of the inclusion-projection composites is still the identity.
Each projection is surjective by its retraction identity. Thus the model is
a quotient and hence a subquotient, so `positive` gives positive composition
multiplicity. The count hypothesis puts its table entry in the required
support.

`separate` composes the original embedding with the maps induced from the
residual projections. The general linear tensor factor carries the identity
map throughout. By `MixedRealization.induceRight_total`, applying the
induced inclusions to the projected vectors and summing gives back the image
under the embedding. If all projected vectors vanish, injectivity forces the
input to vanish. Reindexing the occurrences by a finite ordinal preserves
this argument, including when several occurrences have the same class.
