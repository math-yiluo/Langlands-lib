# Proof that positivity at the real places gives a sum of squares

`Langlands.numberFieldSumSq` argues by contradiction. If $x$ is not a sum of squares, then $-1$ cannot be a sum of squares either, since
$$x=((x+1)/2)^2+(-1)((x-1)/2)^2.$$
Thus the sums of squares form a proper preordering.

For any proper preordering $P$ of a field and any $x\notin P$, `extend_negative` constructs the preordering of expressions $a-bx$ with $a,b\in P$. Multiplicative closure uses $x^2\in P$. If $-1=a-bx$, then $b\ne0$ by properness, and $x=(1+a)b^{-1}\in P$, a contradiction. This extends the initial preordering to contain $-x$.

The union of a nonempty chain of preorderings is a preordering, since any two elements occur together in one member. Zorn's lemma gives a maximal extension. The same adjoining argument shows it contains one of $y,-y$ for each $y$. Its support is zero because the ground ring is a field, so it defines a linear ordering with $x\le0$.

In `ordered_arch` the elements bounded in absolute value by some rational number form a $\mathbb Q$-subalgebra. An element outside the unit interval has bounded inverse. The inverse belongs to the subalgebra and algebraicity gives closure under taking inverses by `IsIntegral.mem_of_inv_mem`. Every element is therefore bounded, giving the Archimedean property. Now `Real.nonemptyOrderRingHom` gives an order-preserving embedding into $\mathbb R$, contradicting the assumed strict positivity of the image of $x$.
