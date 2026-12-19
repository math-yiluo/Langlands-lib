# Orbital matching via elliptic character averages

`HasKPEllipticCharacterAverage` says that at every point in a specified set
where the character has a value, the integral of a function over conjugators
modulo the centre equals a fixed scalar times the conjugate of that value.
Scaling the function scales this scalar by the same factor.

`IsKPCharacterLift.orbital_of_averages` applies to a local character lift
for a determinant twist over a characteristic-zero nonarchimedean local field
containing a primitive $n$th root of unity. It assumes the diagonal cocycle
law for the Hilbert pairing or its inverse and an ordinary scalar character
trivial on $\mu_n$. Suppose continuous tests have vanishing nonelliptic
orbital integrals on the ordinary group and at good elements of the cover.
Use a Haar measure on the cover modulo its centre and its pushforward on the
ordinary group modulo scalars. If the tests have the indicated character
averages on the regular elliptic locus and its preimage, with respective
ordinary and cover scalars $s,t$ satisfying $s=tC^{-1}n$ for the character
lift constant $C$, then `KPHeckeIntegralIdentity` holds at every $x$ with
$x^n$ regular semisimple and the corresponding corrected star lift $x^*$.

Indeed, $x$ is regular semisimple and $x,x^n$ are elliptic simultaneously
by the comparison of the algebras of commuting regular elements. In the
elliptic case `kpStar_scalar_root` gives invariance on scalar root translates.
Thus `IsKPCharacterLift.elliptic_of_star` gives
$$
\Delta(x^n)\Theta_\rho(x^*)=C^{-1} n\Delta(x)\Theta_\pi(x).
$$
Conjugating this identity and multiplying by $t$ proves
`HasKPCentralConjComparison`. Lifts of the centralizer of $x$ commute with
$x^*$, so the central quotient comparison gives the orbital identity. In
the nonelliptic case the two orbital integrals vanish. The proof uses
`HasVanishingNonEllipticCoverOrbitalIntegrals.center_mul_star` with central
factor one to view the cover integral on the quotient for $x$.
