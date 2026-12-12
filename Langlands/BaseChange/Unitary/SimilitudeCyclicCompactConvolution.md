# Weighted integrals along cyclic multiplication

`measurePreserving_splitProductFiberChart` gives product Haar in the coordinates
consisting of the total ordered product and all the entries except the last.
The last entry is recovered by left translation by the inverse of the ordered
product of the other entries. Left invariance and Fubini prove that replacing the
last entry with the total product preserves product Haar.

`integral_splitTensor_orderedProduct` then identifies the weighted pushforward
of a product of tests on a compact group with integration of its fiber convolution.
By `splitFiberConvolution_succ`, a nonempty string of copies of a convolution
idempotent has fiber convolution equal to that idempotent. This gives
`integral_cyclicProduct_idempotent`.

The ordered convolution used here is the one occurring in the split-cycle
orbital integral calculation in Arthur and Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula*, Chapter I, §5, p. 49.
