# Restriction to the norm-one Levi boundary

`boundaryRestriction` proves [BoundaryRestrictionStatement](BoundaryRestriction.md)
for every inducing parabolic $X$. Let $j$ be the Levi embedding, $dm$ Haar
measure restricted to the chosen fundamental domain for $M(F)$ in
$M(\mathbb A)^1$, and $dk$ Haar probability on $K$. There is a unique
continuous complex linear map $T$ from `X.Space` to $L^2(dm\times dk)$
such that, for every continuous normalized section $\varphi$ of $x$,
$$
  (Tx)(m,k)=\varphi(j(m)k)\quad\text{almost everywhere}.
$$
The section formula prescribes $T$ on a dense set. On the completed space
one has $\langle x,y\rangle=C\langle Tx,Ty\rangle$ with a single $C>0$
for the given $X$.

The proper Levi terms in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.5.1, pp. 1204–1205, motivate this comparison.
The proof uses the half-modulus convention of `InducingParabolic` to compare
the weighted realization with the norm-one realization. It requires no
compactness of the norm-one quotient.

## Square integrability

`boundary_finite` starts with the finite squared norm of the section for
`inducedL2Measure`. Rational invariance lets the continuous restriction
descend to $K\times (M(F)\backslash M(\mathbb A))$, with the quotient in
the second variable. Expanding the density and applying Tonelli gives the
integral of the absolute value of the self-pairing kernel. Nonnegativity
of the weight identifies this absolute value with the weighted squared
norm of the section at each point.

For each $k$, `boundary_kernel` factors the integral in the quotient
variable by `lintegral_rationalQuotient_haar`. Write the Levi variable as
$an$ with $a$ in the positive split component and $n$ of norm one.
In `kernel_splitComponent_mul` the two half-moduli cancel the inverse
modulus on $a$. The remaining modulus on $n$ is one. Thus the factors
are the absolute split weight and $|\varphi(j(n)k)|^2$.

The split weight has positive integral by `integral_positive_weight_pos`,
so the integral of its absolute value is nonzero. The change of Haar
measure also contributes a positive factor. Their product $A$ is independent
of $k$. Integrating in $k$ and reversing the order of integration gives
$$
  A\int |\varphi(j(n)k)|^2\,d(dm\times dk)(n,k)<\infty.
$$
In the extended nonnegative reals a nonzero factor times infinity is
infinite. This proves `memLp_boundaryRestriction_of_section` without
assuming integrability on the boundary.

## Extension, uniqueness and the pairing

`exists_boundaryPairing` gives a single positive real $C$ comparing the
pairings of sections with those of their boundary classes. For every such
section of $x$ with boundary class $b$, form the pair $(x,\sqrt C\,b)$.
The two projections of this set of pairs have equal Gram pairings.
`exists_continuousLinearMap_of_inner_eq` therefore gives a continuous linear
map taking $x$ to $\sqrt C\,b$ for every pair. Dividing by $\sqrt C$
recovers the prescribed boundary classes.

`boundary_dense` applies `inducedRealization` with the trivial twisting
character. Its dense space of forms consists of vectors admitting continuous
sections. Two boundary maps agree there by almost-everywhere equality of
their values, so continuity gives `existsUnique_boundaryRestriction`.
For `exists_boundaryPairing_all`, fix a vector admitting a section in the
first slot. Continuity extends the pairing identity to every vector in the
second slot. Now fix any second vector and apply density again in the first
slot. Both extensions preserve the same $C$.
