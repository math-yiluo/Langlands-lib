# The parts that contribute auxiliary labels

`SimpleLifts.VisibleCopies` allows an arbitrary parent set $I$ with
multiplicities `mult`. Each parent has a connected tuple of factors and a
finitely supported function `count` from auxiliary labels to natural numbers.
The structure requires that only finitely many parents have nonzero count
functions and that their connected labels each have a full extension.

`finite_of_tests` gives a sufficient condition for the first requirement.
Suppose finitely many series indexed by the parents are summable and for
each series a positive threshold is fixed. If each active parent has an
entry of norm at least the threshold in at least one series, the active set
is finite. Indeed a summable family tends to zero along the cofinite filter,
so each threshold gives a finite set of exceptions. This criterion leaves
the tests and the lower bounds to be established in an application.

The finite `family` has one index for each active parent $i$ and each label
$u$ in the support of its counts. The weight is
$\mathrm{mult}(i)\,\mathrm{count}(i)(u)$. The lemma `sum` computes the sum
at an individual parent before the factor `mult` is applied. It separates
the dependent sum by parent and uses the empty support for a zero count.
Thus the formula still applies to a parent absent from the index set.

A `Flip` on the parent set preserves multiplicities and counts and acts on
the connected factors of active parents by the specified reflection at one
supplementary place. Its lift preserves the auxiliary label. Since the parent
and label determine the index, applying the lifted permutation twice is the
identity. This supplies the flip used in `CopyFamily` without choosing an
ordering on repeated occurrences.
