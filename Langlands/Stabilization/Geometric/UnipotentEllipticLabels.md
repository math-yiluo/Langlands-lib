# Comparing stable Levi labels by descent

In the geometric rearrangement of James Arthur, *A stable trace formula I.
General expansions*, §10, pp. 139–140, one must identify the stable
coefficient at different occurrences of the same Levi datum. This module
handles a change of presentation with the comparison data of *A stable
trace formula II. Global descent formulas*, §2, pp. 18–22.

Work in universe zero with `Descent.EllipticTransport` and a solution
of the simultaneous coefficient system. `Selection` specifies a stable
label on the quasi-split source and requires ellipticity and admissibility
both there and after transport. The null-space comparison ensures stability
on the target. Assume equality of the two invariant elliptic forms on
corresponding admissible tests.

`Selection.change` uses the isomorphism on tests with scalar one. For
the selected part, admissibility gives the allowed-part condition of
localization. Thus `invariant_eq` gives equality of the two invariant
blocks after pullback. Evaluation proves the elliptic comparison on
all tests of that block. The ordinary and extended basis comparisons
are those of the given transport.

`Selection.auxiliaries` reindexes proper representatives and then stable
labels on their common smaller settings. `image_iff` gives the image
comparison on the selected part. The solution identities express the
two lower ellipticity predicates on the smaller settings, where they
coincide. Admissibility agrees there as well. The weight identity comes
from the proper comparison's dual diagrams.

For each relevant child the two smaller settings and label coordinates
agree, so `related_of_setting` closes the child comparison. This proves
`Selection.related` for the original stable Levi labels. In a resolved
system the setting determines the coefficient case, so equality of
coordinates identifies the full labels. `related_of_coordinates` uses
this observation to apply the result to occurrences specified separately.
The invariant form identity and the hypotheses of elliptic transport
are inputs.
