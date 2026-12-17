# Selection by equality of global component characters

Arthur §1.5 pp. 45–46 (1.5.3)–(1.5.5), Theorem 1.5.2, and Mok §2.5 pp. 34–35 (2.5.1)–(2.5.8), Theorem 2.5.2, select occurrences whose global character equals the canonical sign character. Here both sides use the same presentation. See [Restricted](Restricted.md) for the left side, [Epsilon](Epsilon.md) for the right side and its GL hypotheses, and [Localization](Localization.md) for the maps. The local packets and their place indexing are supplied. In the unitary case take the packet product over places of the base field, even though GL pair factors are indexed by places of the extension.

`Selected` compares on the common quotient, used directly for the unitary and odd special orthogonal cases. `SelectedSp` and `SelectedEven` compare the restrictions to the symplectic and connected even orthogonal presentations. Here local characters in those two cases are supplied on the common quotient and restricted as in the component comparisons of AGIKMS §1.5 pp. 20–21. For an even special orthogonal group the comparison concerns the chosen occurrence with the outer-orbit convention. It does not multiply the count of occurrences by the orbit coefficient.

## Local values and representatives

`Test` at a global vector $x$ equates the product of local values on replicated signs with the product of root-number rows for $x_i\ne 0$. `test_iff` evaluates both characters on this representative. By surjectivity from representatives, `selected_iff` checks all vectors, while `selectedSp_iff` and `selectedEven_iff` check precisely those in the determinant kernel. `selectedSp_full` uses the symplectic comparison isomorphism in odd standard dimension. When the paired remainder identities hold, `selectedSp_local` and `selectedEven_local` also express the tests directly on the corresponding local quotients, using the commutative squares before evaluating the finite product.

## A test with one equation per block

`RowTest` at $a\in\mathbf F_2$ compares the local product on the sum of all generators over $i$ with the root-number row times $(-1)^{a N_i}$. By `rowTest_iff` these are exactly the full-quotient generator comparisons with that factor. `SelectionTestStatement` asks for the following reduction.

* On the common quotient selection is equivalent to `RowTest` at zero.
* In the connected even orthogonal case selection is equivalent to `RowTest` for **some single** $a$ used in every row.

The second test allows extension by the determinant character since the comparison is only on its kernel. If all degrees are even the two choices give identical factors. The generator reduction is stated here, separately from the proved representative and localization identities. No claim about automorphic spectrum decomposition or exhaustion is part of these tests.
