# Smoothing operators at a fixed finite level

Let $F_j$ be an `IsScaledPowerFamily` for Haar measure $\mu$, with positive
scale $a$. For an isometric representation $\pi$ on a complex Hilbert space
with almost everywhere strongly measurable orbits, `integrated` denotes the
operator $X_j$ obtained by integrating $F_j$ against $\pi$. Integrability
follows from compact support and continuity of the convolution powers after
removing the nonzero scale. The integrated convolution formula gives
$X_iX_j=aX_{i+j+1}$.

`levelOperator` is the operator $T=a^{-1}P X_1$ for a bounded operator $P$.
The intended application takes $P$ to be the normalized average at a common
finite level. The hypotheses are separated as follows.

* Trace class of $P X_1$ gives trace class of $T$ by scalar multiplication.
* For inversion-invariant Haar measure the initial symmetry gives symmetry
  of $X_0$, and $X_1=a^{-1}X_0^2$ is also symmetric. If $P$ is symmetric
  and commutes with the action, it commutes with the integrals and $T$ is
  symmetric. If also $P^2=P$, then $T=(a^{-1}P X_0)^2$ is positive.
* A complete subspace preserved by $P$ and all $\pi(g)$ is preserved by $T$.
  The proof passes its orthogonal projection through the integral.

For any $Y$ with $YP=Y$, when $P$ commutes with $\pi$,
`levelOperator_moment` gives

$$
(aY)T^{k+1}=Y X_{2k+1}.
$$

In the initial case the two scalars cancel and $YP=Y$ applies. In the
induction step move $P$ past the integrated operator and use the integrated
convolution formula with second index one. Thus the two sides of a matching
problem can use different positive normalization factors while comparing
the same even numbers of convolution factors.
