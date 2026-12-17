# The SL₂ local coefficient on the full principal series

AGIKMS v3, §2.7, pp. 58–59, Proposition 2.7.3, compares the local
coefficient for the pinned lift with the ordinary Tate gamma factor. In
`IsLocalCoefficient` the scalar is characterized independently of the
factor. It is meromorphic and satisfies

$$
C(s)\Omega(-s,\chi^{-1})(J(s,\chi)f_s)=\Omega(s,\chi)(f_s)
$$

on every `IsFamily`, as an equality on a punctured neighbourhood of each
point. `continuedJ` and `stableOmega` are the explicit formulas for the two
continuations. The order of multiplication places the coefficient on the
**target** side.

`CoefficientStatement` assumes a p-adic field, unitary $\chi$ and self-dual
measure for $\psi$. On $0<\Re s<1$ it states the comparison and uniqueness
for all sections with the original intertwining integral and absolutely
convergent source Jacquet integral. The target uses the continued Jacquet
functional. The reduction from arbitrary sections to the special tests is
motivated by the difference $D_t$ in `SL2Jacquet`, which commutes with $J$
in the domain of convergence.

With $J_0$ from `SL2Continuation` the comparison with Euler factors cleared
reads

$$
\epsilon(s,\chi,\psi)\Omega(-s,\chi^{-1})(J_0(s)f)
 = L(1-s,\chi^{-1})^{-1}\Omega(s,\chi)(f).
$$

The statement includes this identity everywhere, meromorphy of the target
evaluation on families, `IsLocalCoefficient` for the usual Tate factor and
uniqueness up to equality of punctured germs. It imposes no arbitrary value
on a meromorphic coefficient at a pole. The cleared identity is an internal
form of the comparison used to specialize the normalization. This file
states the results without proof.
