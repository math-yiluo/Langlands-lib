# Rank–nullity on nonnegative weights

`sl2Kernel` proves `Sl2KernelStatement`. Let $B_j$ be the sum of the spaces
$W_{j+i}$ over natural numbers $i$. Independence in `sl2Weights` gives
$B_j=W_j\oplus B_{j+1}$ by separating the first summand. The same theorem
gives $E(W_i)=W_{i+2}$ for every nonnegative $i$, so $E(B_0)=B_2$.
By `Sl2Weights.ker_le`, $\ker E$ is contained in $B_0$. Restricting the
domain to $B_0$ therefore preserves the kernel dimension. Rank–nullity
now says $\dim B_2+\dim\ker E=\dim B_0$. Splitting off the first two
summands of $B_0$ and cancelling $\dim B_2$ gives the formula.
