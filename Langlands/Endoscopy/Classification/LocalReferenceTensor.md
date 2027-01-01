# Connected product tests in the ordered stable quotient

This is an internal calculation for the matching of AGIKMS §1.6
(pp. 21–22) used in the co-tempered comparison of §5.4 (pp. 102–103).
It uses the measured identifications and discriminant comparison of
`Charts.ReferenceData` for one ordered cut.

`Charts.orderedPoints` follows the ordered product chart by the changes
of group at the two selected factor keys, in positive, negative order.
Pullback, the ordinary test equivalence, and transport along the target
test identification give `ReferenceData.productTestsEquiv`.
Composing with the stable quotient gives `productClass`. It is onto
the whole quotient because both the quotient map and the equivalence
are onto. Projection to the image of transfer is a separate issue.

`stableReading` evaluates a class at a chosen rational index over a
regular row. On the projected subspace, `projected_reading` identifies
it with the values of the reference chart with the trivial endpoint
specified. Indeed, lift the class to a matching source and a target test,
then use the coordinate matching equations and the source row comparison.

`target_value` applies the measured ordered orbital comparison with
zero source and retains the target equality. The scale identity and
`Transfer.matching` identify the discriminant-normalized value with the
stable orbital of the target test. For `tensor_value`, the pullback of
a pure tensor agrees pointwise with the ordered target of the two
zero-extended factor tests. This uses `Atlas.factorTarget_apply` at
each connected point. Apply the target equality at the selected index,
use its row identification and evaluate the two factors by the measured
principal entries. Thus the stable reading of the tensor is the product
of the principal readings, even before any symmetry averaging.
