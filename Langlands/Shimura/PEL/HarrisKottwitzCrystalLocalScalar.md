# Reflecting a rational multiplier on an integral crystal

Let $X$ be a positive-dimensional abelian variety over an algebraically closed
field $k$ of characteristic $p$. Suppose two isomorphisms $\mu,\lambda$ from
$X$ to $Y$ in the prime-to-$p$ category satisfy $\mu=q\lambda$ after
rationalization, for $q\in\mathbb Q^\times$. Given a `VirtualDieudonne`
realization, `VirtualDieudonne.localScalarOfMultiple` produces a unit of
$\mathbb Z_{(p)}$ taking $\lambda$ to $\mu$ in the original category.

The argument uses the integral equivalence `integralEquiv` and its comparison
`pull_homP` with rational pullback. The height formula gives positive rank
for the integral module of $X$. Choose a basis vector and apply $\mu^*$ to
its preimage under $\lambda^*$. Its coordinate at that vector is $q$ in the
Witt fraction field, so $q$ belongs to the Witt ring. Clearing its reduced
denominator and taking constant coefficients shows that if $p$ divided the
denominator it would also divide the numerator. Thus $q$ is integral at $p$.
Reversing the two maps gives the same for $q^{-1}$. The construction
`PrimeLocalIntegers.unitOfRat` and injectivity of `homPToHom0` finish the proof.

`HarrisKottwitzPrimeLocalTuple.primeToPIsoOfCrystalCompatibilities` applies
this to the pullback of a polarization and the source polarization. Both
are prime-local isomorphisms since duality preserves such isomorphisms.
The Harris dimension is positive, and the rational intertwining identity
on the full algebra restricts to the order by the same injectivity argument.
This gives the two required compatibilities of `PrimeToPIso`. The construction
is the crystalline counterpart of `primeToPIsoOfRationalCompatibilities`.
