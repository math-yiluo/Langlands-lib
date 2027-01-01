# Checking the assigned proper packet

The local character identities and intertwining relations in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3, §§1.6 and 1.10](https://arxiv.org/abs/2410.13504v3),
refer to a specified packet. This module derives a finite test of that
assignment from the [criterion for existence](ProperFiniteChecks.md).

Fix a key $x$ and a presentation $q$ with at least one GL block.
`assignmentDefect` has one coordinate per class $b$ in the full component
quotient. From the normalized character sum of the packet in the table,
weighted by the pairings at $b$, subtract the word distribution for the
chosen section at $b$. Every occurrence contributes, even when several
occurrences share a label. `assignmentDefect_apply` evaluates this vector at
the class of $s+s_\psi$. As $s$ varies these classes exhaust the quotient,
so vanishing of the vector on all tests is equivalent to the assigned
packet having the reference distributions. This includes the complementary
component in the even orthogonal case.

If a `ProperModel` exists, it has precisely the reference distributions by
`ProperModel.distribution`. When the defect vanishes, `packetDetermination`
therefore supplies a bijection of occurrences preserving the labels and the
pairings. `ProperModel.assign` transports unitarity and composes the marking
comparisons with this bijection. It gets the word identities directly from
equality of distributions. `ProperPacket.assign` also transports vanishing
on the complementary component and both character identities, with all
transfer choices unchanged.

## Sampling the comparison

For a linear map on the full Schwartz–Bruhat space with finite dimensional
codomain, `LocalGroup.finite_cosets` selects tests spanning its image and
finds a common subgroup of invariance inside any given open subgroup. At
each smaller compact open level, expand these tests into coset indicators.
Their images still span, so a basis selection detects vanishing with at
most the dimension of the codomain many points. This argument uses the
images on both components together.

`FiniteCriterion.assigned` first takes a level for `FiniteCriterion` and
then refines it by this argument for `assignmentDefect`. At every smaller
compact open level take the union of the two selections. If $P$ counts all
presentations and $D$ is the size of the full component quotient, the union
has at most $(P+1)D$ points. `AssignedChecks` tests the kernel and sections
as in `SectionChecks`, as well as the assignment defect on the same cosets.
For any finite enlargement, `AssignedCriterion` gives the following results.

* The table packet satisfies `ProperModel` exactly when `AssignedChecks` holds.
* It satisfies `ProperPacket` for the reference section exactly when
  `AssignedChecks` and all the tests in a fixed family of simple-side
  overlap bases hold. This works for every such choice of bases.

The implication assumes `FiniteCriterion` and positivity of the reference.
The selections can depend on the operators and the assigned characters.
The theorem does not establish the comparison identities for a given table.
