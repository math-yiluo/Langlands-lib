# Comparison tests from the simultaneous transfer image

This internal reduction concerns agreement of the tempered and co-tempered
constructions for AGIKMS, §5.4, Theorem 5.4.1, pp. 102–103. It uses the
image condition of [simultaneous transfer](../SimultaneousTransfer.md)
in three places. The diagrams must satisfy `NonarchimedeanStatement`,
the formulation there of the nonarchimedean image theorem of
Mœglin–Waldspurger, I.4.11(i).

## Reading projected classes

A `TransferCoordinate` selects an elliptic datum in such a diagram.
Its `projected` space consists of the values at that datum of compatible
families. By the range assertion, each source test gives one such class
with the prescribed regular rows (`forward`). Conversely every such
class admits a source test with the required rows (`backward`). The
second direction first lifts the family through the transfer map and
then represents its source quotient class by a test.

`Side.PrincipalChart` gives coordinates for a factor. It identifies
principal matching on the indicated source and target tests with the
regular row equations. It also reads the orbital values occurring in
ordered matching by linear forms on the stable quotient. Consequently
any projected class gives a connected test with those values and a
principal preimage (`lift`). No claim of surjectivity onto the entire
stable quotient is needed.

## Generation on the ordered coordinate

`Transfers.ReferenceChart` has one principal chart per ordered factor
and an ambient transfer coordinate. Its `realizes` field identifies
ordered matching on the prescribed component with the orbital
equations. Its `source` field compares the two sets of possible source
row values. Thus the ambient projection yields exactly the row values
attained by supported tests (`image` and `attain`).

The set `products` consists of ambient stable classes whose selected
regular values are products of the two readings on projected factor
classes. `Generated` asks that the ambient projection be spanned by
the products lying in that projection. The criterion `generated_of_graded`
obtains this from the first part of `OrderedGradedImageStatement` and
the [leading and generation hypotheses](OrderedGradedImage.md).
The image theorem by itself supplies no such generation assertion.

`common` turns a supported test with product values into an
`OverlapTest` using the two principal lifts. In `generates`, the span
condition therefore puts the orbital values of a given supported test
in the image of the span of common tests. Subtracting a lift leaves
a supported test with zero orbital values. Zero is itself a product,
so the remainder is common as well. `spansSupport_of_image` applies the
simultaneous character evaluations to this source span. The result
requires the three charts and the indicated generation at every
component element.
