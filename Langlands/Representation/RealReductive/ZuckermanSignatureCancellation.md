# Cancellation of compact root factors

Write $T_a f(x)=f(x-a)$. For a list of roots the normalized Euler operator is a product of second differences, and the signature operator is a product of differences of opposite translates. Both contain the same product of forward differences. For a single root the factorizations are

$$
T_{-a}+T_a-2=(T_{-a}-1)(1-T_a),\qquad
T_{-a}-T_a=(T_{-a}-1)(1+T_a).
$$

`backwardProduct` implements a product of $1+cT_a$. The proof commutes such a factor through a list of forward differences and then inducts on the list. Equality of the backward products with opposite choices of sign therefore suffices for equality of the paired counts. Reindexing directions, pulling back by an additive map and translating the initial function are compatible with the recursion.

For the ordinary partition function with a finite set of parts positive under an additive real grading, the product of $1-T_a$ for a list of distinct parts removes exactly those parts. This follows by the single-part cancellation identity. Finally the product is injective on functions supported above a lower bound. After removing one difference the discrepancy is periodic along its direction, and iterating backwards eventually reaches a point below the bound. Induction removes the remaining differences.
