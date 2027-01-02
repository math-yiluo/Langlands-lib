# Positive elliptic trace ratios on a rank-two cover

`HasKPEllipticRayRigidity` is a local condition in arbitrary rank. Fix a
cocycle, a determinant twist, a local splitting and a faithful coefficient
character. Suppose $\rho$ lifts to an essentially square-integrable ordinary
representation $\pi$ and $\tau$ is another genuine irreducible admissible
representation with the same central action. For Haar measure on the cover,
assume the trace of $\rho$ is detected on the elliptic power locus and that
on tests supported there the trace of $\tau$ is a positive rational multiple
of the trace of $\rho$. The condition requires $\tau$ to lift to $\pi$.
It is motivated by the positive rational proportionality in
`KPFixedCentreOppositeRays`.

## Two given lifts

`rankTwo_lift_of_positive_ray` works in rank two over a nonarchimedean
local field of characteristic zero containing a primitive root of the
specified order. The cocycle is the Steinberg construction with the
Hilbert pairing or its inverse and the prescribed defect formula. The
determinant twist is arbitrary. Assume $\tau$ has a character lift to
some ordinary representation $\xi$. The theorem gives an equivalence
$\xi\simeq\pi$ and the lift of $\tau$ to $\pi$.

Index the two pairs by a Boolean. For each ordinary member take its scalar
character. By `IsKPCharacterLift.scalarPower_of_support`, compatibility
on scalar powers holds, so each scalar character kills the roots of unity.
The Steinberg diagonal and determinant twist formulas give the required
torus pairing. For each ordinary test supported on regular elliptic elements,
`kpVanishing_of_ellipticSupport` gives orbital vanishing off that locus.
Apply `exists_kpEllipticPowerTest` to both pairs at once. A single covered
test supported over elliptic powers realizes both ordinary trace values.
The positive rational multiplier therefore compares the ordinary traces
on all elliptic tests. `rankTwo_equiv_of_positive_elliptic_trace` gives
the equivalence, and transport on the ordinary side gives the claimed lift.

## Twist zero

`HasKPEllipticRayRigidity.rankTwo` assumes
`KPMetaplecticCorrespondenceStatement` and proves the local condition at
twist zero in the same Steinberg setting. The principal series input comes
from `rankTwoPrincipalSeries_of_metaplectic` with good regular support,
the induced character formula and local character integrability. Apply
`rankTwoLocalCorrespondence_of_principalSeries` with quasicuspidal square
integrability and star character determination. Its first conclusion
supplies $\xi$ for the genuine smooth model of $\tau$. The prescribed
central action and this lift give the second pair needed above. This
last step retains the discrete correspondence hypothesis.
