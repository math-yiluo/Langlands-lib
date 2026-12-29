# Proof of the ordinary and compact link formulas

`twistedInvariant` proves `TwistedInvariantStatement` using the measured
extension and `Weighted.heightRecursionLaws`.

First put the proper parabolic terms equal to zero outside the strict
order. In the conjugation identity for an ordinary map, remove the
diagonal. On the left its value on a conjugation difference vanishes
because the proper images are off the incidence relation. On the right
the diagonal gives precisely the compact class of the parabolic term
included in the almost compact quotient. For the other conjugation
identity, take the difference of the two sides as a functional of the
geometric distribution. The combination formula of `twistedGeometric`
on a single coefficient identifies each generator value with the point
form. The prescribed point identity thus puts a spanning set in the
kernel of the difference.

Fix a point \(p\). Choose a representative of each generator, choosing
\(p\) for \(\gamma_p\), and take its image height at every level.
`twistedSingular` gives the multiplier law for the measured integral at
this representative. Together with the projection laws and generation
this verifies `WeightedHeights`. The height recursion now constructs
the unique ordinary family with finite height dependence. Its component
identity holds at the specified point. Repeating with each point and
applying uniqueness gives every component identity for one family,
even when the generator map fails to be injective.

Finally, add the diagonal back into the sum of lower terms. The entries
off the order relation vanish, giving the ordinary expansion. For each
geometric distribution the compact row satisfies its recursion by
`twistedGeometric`, and each theta row satisfies its recursion by
`compactThetaStatement`. `CompactSystem.link` applied to these recursions
and the ordinary expansion proves the compact identity of VIII.1.9(3).
