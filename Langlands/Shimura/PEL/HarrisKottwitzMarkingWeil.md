# Pullback of the crystalline pairing

For a rational isomorphism $e:B\to B'$ of abelian schemes over a field,
`VirtualDatum.pullEquiv` is the linear isomorphism from the rational
Dieudonné space of $B'$ to that of $B$ obtained from the contravariant
realization of the towers. Its inverse is induced by the inverse of $e$.
The constructions use the duality data of a `VirtualDieudonne` realization.

The comparison between the abelian dual and Cartier dual towers can be
chosen separately on each side, subject to `IsWeilDual` on both. The
proof of `IsWeilDual.natural` evaluates the two composites on test schemes
and uses `dualTorsionCharacter_dualMap`. This extends the endomorphism
argument of `HarrisKottwitzVirtualAtPWeil` to morphisms between different
abelian schemes. Naturality for the integral lift of a functional then
follows by naturality of the realization of Cartier duality.

`extendDualLift_natural` clears the denominator of a functional to extend
this identity to the Witt fraction field. Rational linearity in the
abelian morphism gives `weilDualLift_rational_natural`. Expanding the
composition defining a rational pullback gives `frameOperator_pullback`.
If $u$ is the induced map on the rational spaces, this identifies the
operator of a pulled-back form with $u P u^*$ for the original operator
$P$. For an isomorphism, `pullEquiv_frameOperator` cancels $u$ and $u^*$
by their respective inverses.
