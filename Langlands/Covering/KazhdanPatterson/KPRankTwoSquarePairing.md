# Local estimates for inner products

`VectorSquareLocal` extends `SquareLocal` to functions $u_i$ with values in a normed additive group. It requires a square-summable family $B_i$ bounding both $\|u_i(0)\|$ and $\|u_i(t)-u_i(0)\|/|t|$ for $0<|t|\le 1$. In particular $\|u_i(t)\|\le 2B_i$ on the whole interval.

The triangle inequality and $(B_i+C_i)^2\le 2(B_i^2+C_i^2)$ give closure under finite sums. Scalar functions satisfying `SquareLocal` may be multiplied by a common $C^1$ factor $a$ using the bound $(2L+|a(0)|)B_i$, where $L$ is a Lipschitz constant on the compact interval. They may also multiply a uniformly bounded family of fixed vectors $v_i$ using the bound $M B_i$ for $\|v_i\|\le M$.

For two families in a complex inner product space with bounds $B_i,C_i$, `VectorSquareLocal.inner` proves `PoleLocal` for $c\langle u_i,v_i\rangle$. Subtract the value at zero by taking the difference in the first slot paired with $v_i(t)$ and the difference in the second paired with $u_i(0)$. Cauchy–Schwarz gives the difference quotient bound $3|c|B_i C_i$. The values at zero are bounded by $|c|B_i C_i$. Both majorants are summable since $B_i C_i\le B_i^2+C_i^2$. This supplies the local estimates needed for the crossed Weyl terms once the individual vector bounds are established.
