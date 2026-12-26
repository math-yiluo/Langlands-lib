# The central integral on a compact lift

The proof implements the support and change-of-lift arguments of
Mœglin–Waldspurger, vol. 2, VIII.2.2, pp. 957–958. The theorem
`centralAverage` proves `CentralAverageStatement` from the hypotheses
specified in [CentralAverage](CentralAverage.md).

Fix $x$ and $\gamma$. If $Tx(z\gamma)$ is nonzero, the height piece of
$x$ at $H(z\gamma)$ is nonzero by `HeightControl.slice`. Its support in
$z$ is therefore contained in the union of the compact fibres indexed by
the finite set of nonzero pieces. The restriction has compact support,
and multiplying by the continuous character preserves compact support
and gives an integrable function. Additivity and homogeneity of the
integral define `avgMap` on compact inputs.

Use invariance of Haar measure under left multiplication to move a
translation of $\gamma$ to the integration variable. Multiplicativity of
$\chi$ yields the inverse character on the output. Applying this identity
to the inverse translation gives the character on translated inputs, so
each translated difference belongs to the kernel of `avgMap`. The kernel
bound gives descent via `LinearMap.liftOfSurjective`. Surjectivity proves
uniqueness and transfers the character law to the quotient. Finally
`integral_smul_measure` and linearity give the simultaneous scaling law.
