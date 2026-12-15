# Permuting the pairwise factors

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, begin the proof of Proposition 4.5.2 with the independence of the product from the order of the summands. This module derives independence of the **continued value at zero** for the quadratic nonarchimedean model by computing its exponent.

Since the action of the Weil lift preserves the norm diagonal, the associated L-representation of a conjugate tensor product is the tensor of the associated L-representations with the second conjugated. `pairExponent_eq` thus writes each exponent as a difference of two conjugate tensor orders. Both are symmetric and independent of the lift. It follows that `pairExponent_comm` and `pairExponent_lift` hold without any assumption on parity.

`pairSum` adds the exponents over $i<j$. For a symmetric integer function, adding this sum to its transpose gives the sum over all ordered pairs with diagonal entries replaced by zero. Reindexing both variables of the latter sum by the same permutation preserves the diagonal and the sum. Cancellation of two in the integers yields `pairSum_perm`, with the dimension function permuted along with the parameters. Lift independence follows term by term.

`pairProduct_reorder` uses `pairProduct_order` for the permuted family. Given the matrix comparison of Mok's parity conditions (arXiv:1206.0882v5, §2.2) and a common parity for the chosen lift, the continued value is $(-1)$ raised to the original `pairSum`, which may be computed with any lift. This argument makes no claim of equality away from zero.
