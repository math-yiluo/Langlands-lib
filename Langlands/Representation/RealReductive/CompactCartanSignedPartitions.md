# Signed partition coefficients

`Zuckerman.signedPartitions` sums the products of the signs of the parts of each multiset partition. This is a combinatorial construction for the signature test in `CompactCartanZuckermanUnitarity`. Finiteness in the application follows by evaluating the imaginary part at the element defining the positive system.

Splitting off one occurrence of a part of sign $-1$ yields a recursion. Adding the coefficient translated back by that part removes all partitions using it. Induction over a list without repetition proves the product formula. For `vermaRootSign`, compact roots have sign $-1$ and the remaining roots have sign $1$. Thus removing the compact positive roots gives exactly the unsigned noncompact count. `hasVermaSignatureProduct_signedPartitions` verifies the numerical product for the shifted signed count. It makes no claim about the inertia of an invariant form.
