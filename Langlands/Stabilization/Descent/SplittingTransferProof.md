# Proof of contraction after transfer

`Langlands.Stabilization.Descent.splittingTransfer` proves
`SplittingTransferStatement`, the fixed-Levi tensor calculation of
Mœglin–Waldspurger, vol. 2, VII.2.4, pp. 783–786.

`splittingPush_single` computes a push using `Finsupp.lsum_single`.
`splittingContract_tmul` computes a contraction by mapping a pure tensor
and identifying $\mathbf C\otimes A$ with $A$.

Expand the tensor family $D$, distribute the linear map across the sum and
write the filtered sum on the other side with a zero branch. It suffices
to compare the two results for each datum $j$. Compare linear maps on the
whole space of families before evaluating at $K_j$. By `Finsupp.lhom_ext'`
and `TensorProduct.ext'`, it suffices to start with a single class $x$ and
a pure tensor $k\otimes d$.

For a good index, the right side is supported at $p(q_j(x))$, with value
\[
  r(T_j k)\, I(L_j d)
   = \sum_s b_{js}\,\sigma_{js}(k)\, I(L_j d).
\]
Distribute the single-class embedding over this sum. By the commuting
square every term on the left lands at the same class. Its induced and
transferred vector $H_{js}(I'_{js} d)$ equals $I(L_j d)$. Moving the scalar
through the linear maps now identifies each summand.

For a ramified index the value on the right is zero since $r\circ T_j=0$.
Thus the entire composite linear map is zero, as required for the omitted
indices of the filtered sum. This accounts for the change of range in (8).
