# Proof of the comparison with neutral reduction

`tameNeutralReduction` proves `TameNeutralReductionStatement`. Write
$s=\rho(g)$ and let $A$ be the integral closure of $K[[t]]$ in $L$.
For an equivariant character $p:X\to L^\times$, the kernel condition
`tameNeutral` from `TameQuotientStatement` means exactly that $p$ lifts
to a character $q:X\to A^\times$ whose reduction lies in the identity
component of $\operatorname{Spec} K[X_I]$. In the given tame coordinates
with generator $\sigma$, this comparison applies to any finitely generated
abelian group $X$ on which every action operator is a nonnegative power of
$s$.

`integralUnit_injective` gives injectivity of the map on units induced by
the inclusion of the integral closure in the field. `tameOrder_one_iff_lift`
uses `tameOrder_one_iff` to choose an integral unit above each order-zero
character value. Injectivity then proves the multiplicative law and uniqueness
of the lift. Conversely, `tame_integral_spec` gives order zero on each
integral unit, written as $1$ in the multiplicative copy of $\mathbb Z$.

`tameResidue_fixed` computes the residual character as the leading
coefficient of the generic one. In the formula for rotation the extra power
of $\zeta$ is trivial because the order vanishes. This gives invariance
under the chosen generator and hence under every power of it.

`fixedTorusSpecPoint_neutral_cyclic` uses `cyclic_coinvariant_relations`
to replace all inertia differences by the range of $s-1$ in the component
criterion `fixedTorusComponents`. Thus the reduction must take the value
$1$ on every $x$ for which $n x=s z-z$ for some $n>0$ and $z\in X$.
This is exactly the torsion test in `tameNeutral`. The forward
implication uses injectivity once more to identify each witness in
`tameNeutral` with the corresponding value of the lift. In the reverse
direction the lift itself supplies all witnesses.
