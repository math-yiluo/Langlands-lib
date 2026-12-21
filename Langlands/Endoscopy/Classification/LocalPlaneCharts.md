# Ordinary standard charts for the p-adic Arthur plane

The principal data at the two keys of a swap carry two standard
representations and their extensions. `PadicPlane.Charts` gives
topological group identifications of their groups with the same
$\mathrm{GL}_n(F)$, taking the ordinary pinned twist to the two twists
in the principal data. Here $F$ has its canonical p-adic topology.

For $n>0$, `Charts.comparison` constructs a `GLComparison`. Pulling
back the old representation gives an irreducible representation of
$\mathrm{GL}_n(F)$ and hence finite length. `Charts.complex` uses
`GLComplex.pinned` with the identity field automorphism and the old
extension. The intertwining law follows from the old chart and
`glTwist_one`. A support shape exists by `GLComplex.exists_support`.
The identification of the resulting input with the pullback of the
old model is the identity.

`Charts.Plane` specifies identity extensions and requires the pulled
back target to be inequivalent to the input and a subquotient of its
normalized induction after normalized Jacquet restriction along the
complete flag. These are the two functors defining the complete-flag
term, so `Charts.standard` gives the comparison used by
`PadicPlane.cuts_application`.

`PadicPlane.charts_application` applies that result to the ordinary
$\mathrm{SO}_3$ plane in AGIKMS §5.4. With the degree induction,
ordinary catalog, packet realizations, endpoint conditions and two
matching transposes, it gives both character identities in the two
conventions, the Arthur trace, multiplicity freedom, the prescribed
pairing and the negative of the cut sum for the extended GL character.
The GL complex and support in this sum are constructed from the charts.
