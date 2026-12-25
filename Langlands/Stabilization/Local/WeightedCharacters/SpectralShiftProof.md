# Proof of the spectral shift and the ratio formula

`spectralShift` proves `SpectralShiftStatement` for the formulas at the
beginning of p. 1178 of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.4.1.

An element $t$ of the simultaneous fixed centre lies in the dual group.
Hence $(t,1)$ lies in the L-group and $(t,1)x_i=(t g_i,w_i)$ stays in
it.

Each element of the simultaneous fixed centre commutes with the twisted
endoscopic element. Indeed it commutes both with the twist and with the
dual Levi element obtained by dividing the endoscopic element by that
twist. Monotonicity of the connected component of the identity now puts
the neutral subgroup of the fixed centre in the endoscopic dual group.
Multiplication by its elements over the identity of the Weil group
preserves the endoscopic extension.

On the weight space $V$, the action of $t_i g_i$ is the action of $g_i$
followed by multiplication by $\alpha(t_i)$. This proves stability and
gives an equality of restricted operators. Evaluate the Euler polynomials
by `LocalFactor.eulerPolynomial_eval`. Since $N_i>1$, the factor
$N_i^{-s}\alpha(t_i)=N_i^{-s}N_i^{-d}$ is $N_i^{-(d+s)}$. We can thus
use the Euler product for $L$ at $d+s$ whenever $\Re s$ exceeds its
original threshold minus $\Re d$. Translation preserves meromorphicity.
`HasPartialL.unique` identifies any other continuation with this translate
on punctured neighborhoods.

`HasPartialL.nonzeroMeromorphic` propagates an assumed identically zero
germ by the meromorphic identity principle to a point strictly inside the
Euler half-plane, contradicting nonvanishing there. Consequently both $L$
and its translate by one are nonzero on a punctured neighborhood of each
point. Their quotient is meromorphic with the same nonvanishing property.
Finally `adjointLFactorization` gives the product identity for the
continuations on punctured neighborhoods. Apply this identity at $z$ and
$z+1$ and distribute division over the finite product. Translation by one
maps punctured neighborhoods to punctured neighborhoods, which suffices
regardless of the values assigned at isolated singularities.
