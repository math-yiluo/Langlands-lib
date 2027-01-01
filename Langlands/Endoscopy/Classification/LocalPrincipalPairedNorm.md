# Entry and separation for paired classical norm chambers

`PrincipalCuts.PairedNormStatement` gives the two comparisons used by
`PinnedChambers.ofModels` for a nonempty family of ordinary labels. It is
an internal matrix criterion for the Levi comparison in Xu (2017),
Appendix A, pp. 946–950. The empty family for a nonsplit middle cut has
its own criterion in `LocalPrincipalNonsplitNorm`.

Use paired block weights with the same bound on both sides and matching
weights on the left half. `Orientations` asks for the standard ordering
and requires every ordering to commute with reversal. Outside even special
orthogonal groups all orderings are trivial. Distinct labels require the
even family with no zero block. In the even family of positive rank, when
no left coordinate has weight zero, an ordering of negative sign is required.

The geometric GL representation is surjective, intertwines the pinned
inverse transpose, and reads the value as the twisted norm. Each ordinary
representation has image `ordinaryMatrices` and reads its own value.
The origins belong to the corresponding geometric Levi subgroups. For
distinct labels a change of basis by an isometry of determinant different
from one relates the representations. On the pinned tori the GL diagonal
has unit entries $a_i$ and the ordinary diagonal has paired entries $e_i$
in the indicated ordering. The left entries of $e$ have the absolute
values of the GL ratios $a_i/a_{i^{\rm rev}}$ at the corresponding left
positions.

For every nonzero scale of norm less than one, at most one ordinary label
admits chamber entry at a given geometric point. `NormChambers` also
holds for the GL and ordinary chambers. Thus on the pinned torus, when
the target class has a strongly regular rational representative, GL entry
is equivalent to entry at some ordinary label. Identifying the actual
transfer chart and establishing the matrix hypotheses for it remain
separate steps.
