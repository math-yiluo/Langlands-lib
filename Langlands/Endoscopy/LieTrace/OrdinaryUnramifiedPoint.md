# Equivariant regular toral points over a local field

Let $F$ be a nonarchimedean local field with residue field $k$ and separable
closure $\Omega$. For a finite unramified Galois intermediate extension
$E/F$, `ToralPoint.integerAction` lifts residue Galois automorphisms to
ring automorphisms of the integers of $E$. It uses the inverse of the
isomorphism on Galois groups induced by reduction. The lemma
`integerAction_residue` verifies equivariance of the residue map.

For a based datum $D$, let a finite unramified quotient $\pi$ of the absolute
Galois group act on $D$ through a homomorphism $\rho$ into automorphisms of
the underlying root pairing. Assume that the Weyl group order is a unit in
$k$ and that the number of roots is strictly less than $|k|$.
`ToralPoint.exists_unramifiedRegular` produces a toral Lie point $Z$ over
$\Omega$ such that all character values are integral and fixed by inertia,
every root value is a unit, and for each $\sigma$ and character $\chi$,
$$
\sigma(Z(\chi)) = Z(\rho(\pi(\sigma))\chi).
$$

The quotient factors through a finite unramified Galois stage by
`LocalModel.exists_unramified_stage`. Identify the base residue fields of
the local field and its valuation ring via `localResidueEquiv`. Use
`exists_lift_regular` from `OrdinaryToralLift` with the action above to get
an equivariant linear map into the integers at this stage. Its root values
have nonzero reduction. Inclusion into $\Omega$ preserves integrality and
sends the root values to units, giving additive valuation zero. The stage
lies in the inertia fixed field. Restriction of automorphisms to this normal
extension gives the asserted equivariance. This construction works in both
characteristics and does not require the extension degree to be prime to
the residue characteristic.
