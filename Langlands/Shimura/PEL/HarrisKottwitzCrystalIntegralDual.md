# The self-dual Witt lattice of a prime-to-p polarization

Let $M$ be the integral Dieudonné module of the kernel tower of an abelian
scheme over a field. Write $W$ for the Witt ring and $L$ for its fraction
field. We view the integral dual of $M$ inside the $L$-dual of its
rationalization by extension of scalars. `dual_baseChange_iff` identifies
this image with the functionals taking values in $W$ on $1\otimes M$.
The converse constructs the restriction using injectivity of $W\to L$.

`VirtualDieudonne.integralPull` applies the integral realization to the
prime-local kernel tower functor. Its scalar extension agrees with rational
pullback by `pull_homP`. Thus even after passage to duals the action of a
prime-local morphism preserves integral functionals (`dual_pull_homP`).
`integralEquiv` uses functoriality and contravariance to give the inverse
for a prime-to-$p$ quasi-isogeny.

Given a tower isomorphism from the dual abelian tower to the Cartier dual
and a prime-to-$p$ polarization, `VirtualDatum.integralFrameOperator`
composes the integral duality comparison with pullback by the polarization.
`frameOperator_baseChange` identifies its values with the rational frame
operator on integral functionals. Since the integral operator is onto $M$,
`frameOperator_selfDual` shows that a rational functional $x$ is integral
exactly when $x(\operatorname{frameOperator}(y))$ is integral for all
integral functionals $y$. This argument uses invertibility alone. It does
not require alternation or any compatibility of the tower isomorphism with
the Weil pairing.
