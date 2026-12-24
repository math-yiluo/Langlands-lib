# Restricting logarithms and integral periods

`TorusLogarithm.PeriodProjection` relates the period construction of `TorusLogarithm` to `LocalDuality.IsExponentialBoundary`. Its lattice $D$ carries an action of a quotient $G$ of the acting group $W$. The restriction of a logarithm to $D$ takes values in additive complex forms. This restriction is equivariant for the contragredient action, kills the image of the logarithmic differential and agrees with an integral linear form on each period.

For a logarithmic lift with point component $s$, write $L$ for its restriction. The first period, evaluated on $x$ after restriction, is
$$
L(\rho(w)^{-1}x)-L(x).
$$
The differential term drops out. When $\rho$ is surjective, `exists_boundary` chooses one lift of each element of $G$. The displayed formula proves the dual cocycle equation and shows that inflation recovers the projected period at **every** lift. The hypothesis on the exponential of $L$ then gives the prescribed fixed dual point.

`evaluation_cycle` proves directly that contracting this kind of dual cocycle with a tensor one-cocycle gives a two-cocycle. On pure tensors the contragredient action cancels the action on the second factor. Extending by addition and using the tensor cocycle equation gives the required cancellation in the two-cocycle equation. This fixes the order of the cup factors used in `LocalDuality.ExponentialCup`.
