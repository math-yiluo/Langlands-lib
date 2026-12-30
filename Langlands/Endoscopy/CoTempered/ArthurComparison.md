# Comparing regular Weyl operators at zero

`ArthurComparisonStatement` is a consequence of the coefficient definition
`ArthurSection.Regular`. It isolates the finite sum step in induction by
stages. A slice of a section in a product induction can have several pure
tensor terms. In a comparison with the moving factor, inserting the fixed
vectors gives linear maps $\tau_i$ on the inducing spaces.

Take two Weyl lifts $w,w'$ with regular Arthur sections $C,C'$ and left
translation scalars $c,c'$. The groups and inducing spaces may differ.
`ArthurSection.MatchesWeyl` asks that the map $\iota$ from the second Weyl
quotient to the first preserve the given measures after conversion to
common-Levi coordinates. On the nonempty intersection of the two open
regions the products of the left translation scalar and the reciprocal
normalizer must agree up to an entire function $b$ with $b(0)=1$.

Fix points $x,x'$ and sections $f,f'_i$. For each representative $v'$ of
the second Weyl quotient suppose a representative $v$ of its image satisfies

$$
f(w^{-1}v x)=\sum_i\tau_i(f'_i(w'^{-1}v'x')),
\qquad H_C(w^{-1}v x)=H_{C'}(w'^{-1}v'x')+a
$$

for one real $a$. Assume also that smooth dual functionals pull back through
each $\tau_i$ to smooth dual functionals. For a closed first Levi and a
smooth first inducing representation, the theorem gives

$$
(R_w f)(x)=\sum_i\tau_i((R_{w'}f'_i)(x'))
$$

for `Lift.normalizedOperator` at zero. This assertion uses the specified
geometric and normalization compatibilities. It does not assert their
existence for arbitrary packet data.
