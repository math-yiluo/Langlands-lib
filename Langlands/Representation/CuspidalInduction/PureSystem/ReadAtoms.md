# Reading class selections on simple copies

For a smooth $G$-module $V$, `Piece` is the smooth object on a
subrepresentation of $V|_K$. `Sel.onRestriction` evaluates the
[selection action](../LocalCenter/Action.lean#L34) on this restriction.
On a simple subrepresentation the action is identity or zero, by applying
`act_of_keep` and `act_of_not_keep` to the inclusion. Thus `Sel.atom_iff`
reads selection as containment in the range. A nonzero atom cannot be
both fixed and killed.

Let $J\le K$ and assume the action for $J$ is central for $K$. In
`Sel.constituent_iff` a nonzero map from a simple $J$-object into a
restricted $K$-atom gives a nonzero vector of that atom. If the object is
kept then the vector is fixed. Fullness of the range gives containment of
the whole atom. Conversely, containment rules out killing that vector.
`Sel.up_atom_iff` combines this with the existence of a simple
[constituent](../Contact.lean#L28) to express the action of
[`Sel.up`](../LocalCenter/Selection.lean#L68) on classes by the same
range test. These arguments use no irreducibility or dimension assumption
on $V$.
