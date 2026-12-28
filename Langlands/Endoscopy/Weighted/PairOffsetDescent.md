# Comparing rational classes at a common toral target

This is a descent calculation for the unramified exceptional pair in the
local counts of Halleck-Dubé, Lemmas 16.20 and 16.21 (pp. 158–160).
It uses `LocalLieFamily.PairPositions` and applies to the rational classes
represented there. It does not assert that every torus cocycle occurs.

Write $L$ for the inertia fixed field, $g$ for the distinguished change of
coordinates and $a_c$ for the change carrying the endpoint of $c$ to the
same Lie element $Y$. Put $d_\sigma(a)=a\sigma(a)^{-1}$. In these
coordinates `act` is the Galois action
$$
\sigma * t=d_\sigma(g)\sigma(t)d_\sigma(g)^{-1}.
$$
It preserves the pinned torus in the Levi over $L$ (`act_mem`), since
that torus is exactly the stabilizer of $Y$ and $d_\sigma(g)$ carries
$\sigma Y$ to $Y$. The identity for products of defects gives the cocycle
law `offset_mul` for $z_c(\sigma)=d_\sigma(a_c)d_\sigma(g)^{-1}$ under
this action.

The criterion `eq_iff` says that $c=c'$ precisely when some torus point
$t$ over $L$ satisfies
$$
z_c(\sigma)(\sigma*t)=t z_{c'}(\sigma)\qquad(\sigma\in\operatorname{Gal}(L/F)).
$$
Indeed, expanding the equation gives Galois invariance of $a_c^{-1}t a_{c'}$.
`intertwine_iff` uses affine point descent to express this as extension of
an $F$-point of the Levi. As $t$ fixes $Y$, that point conjugates the
endpoint of $c'$ to the endpoint of $c$ after extension. Injectivity of
Lie extension gives rational conjugacy over $F$, hence equality by
`GeometricLie.rationalClass_eq_iff`. For the converse take $t=1$.
`distinguished_iff` specializes the criterion using the trivial offset of
the distinguished class.
