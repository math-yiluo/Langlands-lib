# Compact averages of mixed coefficients

For continuous functions $F,D$ from a real reductive group to a complex inner product space, `average R F D` is the function

$$
\Phi(g)=\int_K\langle F(kg^{-1}),D(kg^{-1})\rangle\,dk.
$$

Here $K$ has probability Haar measure, and the first argument of the inner product is conjugate linear. The function $\Phi$ is continuous by integration over a compact set and right $K$-invariant by right invariance of Haar. `average_mul_left` transfers invariance of the mixed coefficient under right translation by $h^{-1}$ to invariance of $\Phi$ under left translation by $h$.

This construction serves the same-Levi integrals in [AGIKMS, Appendix A.6, p. 151](https://arxiv.org/abs/2410.13504v3). Write $s:X\to G$ for a continuous family of representatives. `RadicalIntegral` asks that on $K$ the function $J$ be represented by the absolutely convergent integral

$$
J(k)=\int_X F(k s(x)^{-1})\,d\mu(x)
$$

with an integrable bound on the norm of the integrand independent of $k$. If $D(g s(x)^{-1})=D(g)$, `RadicalIntegral.pair_left` gives

$$
\int_K\langle J(k),D(k)\rangle\,dk=\int_X \Phi(s(x))\,d\mu(x).
$$

The proof first treats the swapped pairing in `pair_right`. The bound times $\|D(k)\|$ is integrable on the product. Passing the inner product through the Bochner integral and applying Fubini gives the desired formula with $D$ in the first slot. Complex conjugation gives `pair_left`.

`norm_kernel_compact` proves the uniform estimate with bound equal to the Weyl weight times the compact sup norm of the section. It translates the argument of the estimate at the identity by a compact element, preserving the sup norm bound. `radicalIntegral_of_realizes` applies this to the operator of `WeylLift.Realizes` with representative $1$, unitary inducing data and integrable weight, assuming that the quotient classes of the given representatives push the measure forward to the one in that operator.
