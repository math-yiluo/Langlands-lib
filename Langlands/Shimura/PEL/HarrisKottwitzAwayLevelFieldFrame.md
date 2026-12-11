# Away levels over an algebraically closed field

`AwayLevel.ofFieldFrame` constructs a prime-to-\(p\) level structure from a
Weil-compatible frame at the identity point of the spectrum of an algebraically
closed field. It takes the level orbit after transporting the frame to each
geometric point via `AwayFrame.pathEquiv`.

The finite étale fundamental group at the identity point is trivial, so any
two paths from that point to a given point coincide. Composition of rational
Tate transport then gives the compatibility of the constructed orbits.
`AwayLevel.ofFieldFrame_orbit_identity` computes the orbit at the identity
point using reflexive transport, and `AwayLevel.ext_orbit_identity` recovers
equality of level structures from equality of those orbits.
