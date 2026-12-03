# Allowed enumerations and adjacent exchanges

`KPMultisegmentOrdering.ofList` indexes an actual list by the sum of its segment degrees.
The associated multisegment is the multiset of entries in the list. The condition
`IsPrecedenceOrdered` is equivalent to the pairwise list condition that no earlier
entry weakly precedes a later entry.

Two allowed lists that enumerate the same multiset of presentations can be joined by
adjacent exchanges. Move an occurrence of the first entry of the target list to the front
of the starting list. The entries it passes cannot precede it in the first list, and it
cannot precede them in the target list, since they occur in the remaining tail. Deleting
the distinguished occurrence leaves two permutations of the remaining entries, so the
argument iterates. This supplies the combinatorial exchange used for enumeration
independence in Kaplan, Lapid, and Zou, Theorem 7.5. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

For two allowed enumerations with the same multiset of supports, the list permutation
of those supports matches occurrences. Reorder the presentations from the second
enumeration according to this matching. Each position of the resulting list has the
same support as its counterpart in the first enumeration. Weak precedence depends
only on the two supports, so this intermediate list is allowed, and the adjacent
exchange argument applies to it and the second list.
