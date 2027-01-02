# Occurrences in one contracting coset

`LocalGroup.Cut.Slice.Chamber D` says that the given shift is central,
that $D$ is a contracting chamber for the cut, and that the translated
level coset lies in $D$ with constant root. `Chamber.of_onRay` specializes
`Descent.OnRay` to a point of nonzero test value.

For an ambient and a Levi occurrence, `Chamber.Lifts` uses the measured
`Descent.InChamber` condition at that central element. In particular
`lifts_of_translate` applies when the canonical measured translate lies in
the chamber and extends to an orbit corresponding to the ambient one.
By `Descent.chamber`, conjugacy to each shifted point in the coset is then
equivalent to Levi conjugacy to the unshifted point. Taking witnesses in
both directions gives `Chamber.compare`. The two occurrences are active
together and, when active, satisfy the full `Slice.related` comparison,
including its measure and Jacobian conditions.

## Exactly one label on a nonempty slice

Let each list $U_t$ have a bijection of its full index set with that of
$X$ preserving and reflecting activity. The disjoint union of the active
indices is in bijection with the active indices of $X$ precisely when
an active index of $X$ forces the label type to be inhabited and
subsingleton. `ClassList.restrict` uses the given bijections on values.
The label condition gives injectivity and surjectivity on the active
subtypes. If the ambient slice is empty it imposes no condition.

For the converse `ClassList.labels_of_equiv` allows *any* bijection from
the active union. Its inverse at an active index produces a label. For
each label, follow the inverse of its list bijection by inclusion into the
union and the given active bijection. This gives an injection of the
finite active ambient list into itself, hence a surjection. Thus every
other label with an active index has the same image somewhere, forcing
equality of labels by injectivity on the union.

These are internal consequences of `OrderedPartition` and
`LocalPrincipalChamberProof`. They keep repeated occurrences separate.
The label obstruction applies only when **each** whole-list bijection
preserves and reflects activity on the slice in question.
