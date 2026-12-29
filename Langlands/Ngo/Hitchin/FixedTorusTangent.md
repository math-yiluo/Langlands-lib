# Finiteness and the tangent space of a fixed subgroup

Let a finite group \(G\) act by \(\rho\) on a lattice \(N\) with finite
basis \(b=(b_i)_{i\in I}\). Let \(T\) be the split torus over a field
\(k\) with these cocharacters. Write
\[
  \rho(g)b_i=\sum_j a_{ji}(g)b_j .
\]
The group scheme `fixedTorus k b ρ` is \(T^G\), the simultaneous fixed
subgroup. It can be nonreduced.

`FixedTorusTangentStatement` gives two conclusions.

* If the integral coinvariants \(N_G\) are finite, then \(T^G\) is
  finite over \(k\), in every characteristic.
* The structure map of \(T^G\) is formally unramified if and only if
  the only vector \(x\in k^I\) satisfying
  \(\sum_i a_{ji}(g)x_i=x_j\) for every \(g,j\) is zero.
  This equivalence holds without the finiteness hypothesis on \(N_G\).

This is a derived criterion for the fixed subgroup in
`PointedCameralRankStatement`. On the anisotropic chart the vanishing
of the integral invariants gives finiteness of the coinvariants by
`coinvariantFiniteness`. The annihilation assertion of
`fixedTorusCoinvariants` puts the fixed subgroup in the finite
\(|G|\)-torsion of \(T\). The second assertion comes from differentiating
the monomial equations of `PowerCoordinates` at the identity. It
isolates the extra condition over the ground field when the stabilizer
order can vanish in \(k\).
