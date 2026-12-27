# Incidence and phase of a signed separable fiber

`SignedPhaseSlicesStatement` uses the setting of `SignedSeparableSlicesStatement` and requires the Haar measure $\nu$ on $H$ to be right invariant as well. The base is a characteristic zero nonarchimedean local field $F$, with a finite normed extension $E$ and an involution $\sigma$ over $F$. The group $H$ and its module of coordinates $T$ are identified by topological embeddings with the fixed group and the signed skew matrices of size $n+1$, with the conjugation action. The chart $e$ at zero realizes the exponential, $z$ maps to the opposite unit shift and the germ satisfies `SignedGermData` with distinguished label $r_0$.

There is a continuous family of linear maps $C_y:F^m\to T$ and there are quotient orbit terms $N_r$ at points $x_r$ representing the regular distributions, with $x_{r_0}=z$. For each choice of additive Haar measure on the parameter space there are positive frame masses $c_r$ at the $x_r$. Fix $v$ with separable characteristic polynomial in the matrix realization. Call a row covering if its terms belong to distinct $H$-orbits and these orbits exhaust exactly the part of the ambient conjugacy class of $i(v)$ in $i(T)$. There exists a nonempty covering row with closed orbits and all weights one.

For **each** covering row $A$ at this $v$, write $X_j$ for its points. There are positive frame masses $a_j$ and a function $J$ from regular labels to row indices such that for every $s\in F^\times$ with $\|s\|<1$,
$$
x_r\in\overline{\{s^{2l}g^{-1}X_j\mid l\in\mathbb N,\ g\in H\}}
\quad\Longleftrightarrow\quad j=J(r).
$$
Replacing the row weights by any $w$ gives `RegularSlices` with coefficient $w_{J(r)}c_r/a_{J(r)}$ for the original germ. When every incident weight is nonzero, rescale just the regular distributions by
$$b_r=|w_{J(r)}|c_r/a_{J(r)}>0.$$
Then the slice coefficients are $\Delta_r=w_{J(r)}/|w_{J(r)}|$ of norm one for every such $s$. The distinguished normalization $b_{r_0}=1$ is equivalent to $|w_{J(r_0)}|c_{r_0}=a_{J(r_0)}$.

This reduction combines the signed separable fiber calculation with regular frame normalization and independence of incidence from a contracting square ray. It gives a criterion for the positive rescaling in `SignedTableStatement`. It supplies no identity for the absolute values of transfer factors and makes no comparison of different separable fibers.
