# Transport of integral lifts at a common toral depth

The character graph defining `PairedPoint` transports two pieces of data needed in a local approximation argument. It preserves fixed Levi orbits and every uniform lower bound on the valuations of character coordinates. These arguments work in the lattice-compatible characteristics, including characteristic two when permitted.

## Rationality of the transported orbit

`PairedPoint.weyl` expresses compatibility with the action of two lattice automorphisms that intertwine the rational pullback. The action on a toral vector uses the inverse automorphism. Compatibility of the inverses therefore takes any integral pair on the character graph to another such pair.

For `PairedPoint.fixed`, start with an arbitrary representative of the second orbit. Lift its Weyl transformation to the first Levi using `leviPartnerLeft`. Apply the two group actions and the same additive change of values to this pair. Since the first orbit is fixed, a Levi Weyl transformation takes the resulting first point back to the original one. Use `leviPartnerRight` for this last transformation. Uniqueness on the character graph identifies the resulting second point with the original second point. This proves the fixed condition for every representative.

## Bounds and integral lifts

In `PairedPoint.lower_bound`, the denominator theorem supplies a positive integer $d$ prime to the characteristic and an integral character map $f$ such that $dY(y)=X(f(y))$ for every character $y$ on the second side. The image of $d$ is a nonzero element of the prime field and has additive valuation zero. Thus a common lower bound for all coordinates of $X$ is also a bound for $Y$.

`ToralMatch.paired` applies this argument to the difference between a new point pulled back to the original separable closure and the original point. This preserves the required jet bound. The root bound for the original second point is supplied separately. `ToralMatch.PairedLift` records the orbit representative, integrality, pairing and jet conditions for a second lift. To prove `ToralMatch.exists_paired`, choose the unique partner of an upper representative of an integral rational regular parameter. The jet comparison gives regularity, the fixed-orbit calculation gives Galois descent, and the bound with lower endpoint zero gives integrality. This constructs the second parameter without another approximation step.
