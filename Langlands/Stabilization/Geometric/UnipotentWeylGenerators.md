# Generating tests for Weyl comparisons

For the comparison of restriction and transfer in Arthur, *A stable
trace formula I*, §10, pp. 139–140, consider the Levi and group positions
at one enlargement of the place set. The module reduces the spanning
condition on the joint test family to individual comparisons. It uses
the regular stable and transfer evaluations of §1, pp. 17–21 and §4,
p. 64 through the original tests and their common presentations.

`Pullbacks.Products` chooses linear rows at the product positions and
identifies their presentations at zero with the given pullbacks.
`Products.data` extends these identifications to every input.
`Products.Generators` requires the following comparisons.

* For each product position and visible reference index, the two
  pullbacks differ by a stably null test on a spanning set.
* For a flag the same condition applies if the reference index is
  visible or the stable integral of the flag is nonzero. In the latter
  case an invisible reference index must be among the extra indices
  of its row family at zero.

The spanning sets can depend on the position and the indices.
`levi_null` and `group_null` apply `Common.null_of_generators` separately,
using linearity of the restriction and of the transferred flag tests.
The fixed extra set carries the detection condition over to every
input. With the omitted terms handled, `allTests` constructs the
simultaneous tests and `span` uses the whole input space as its generating
set. There is no intersection of the separate generating sets.

For omitted terms `same_absence` checks the two kinds of indices
directly. The projected image is absent independently of the value
of the input function. Thus `span_of_support` only needs ramification
or vanishing for indices whose image is present, which can be checked
on the index factor at the zero input.

`span_of_arithmetic` treats one new finite place. An omitted product
position is proper and ramified by `LeviLists.omitted`. Given an
arithmetic comparison at the same elliptic class, ramification passes
to its representative and `ArithmeticComparison.omitted` gives the
required ramified integral. For an omitted flag, either support is
excluded directly or a supplied arithmetic comparison gives a flag row
for an extension of a ramified datum. The support theorem then forces
the stable integral to vanish. The theorem uses the raw families,
membership and conjugacy measure hypotheses for these calculations.
It leaves the construction of the indicated arithmetic comparisons,
common presentations, linear test choices and generator comparisons
to the particular realization.
