# Differentiation of unitary Lie orbital chamber jets

The regular angular locus is covered by convex ordered chambers. Each
chamber is open because its defining strict inequalities are finite in
number. The limit jet `unitaryLieChamberJet` agrees with the ordinary
iterated Fréchet derivative in the chamber by continuity there and
uniqueness of the limit.

`hasFDerivWithinAt_unitaryLieChamberJet` gives the derivative of the
order \(k\) jet within the chamber closure as the order \(k+1\) jet with
its first argument curried. The existing chamber limit for order \(k\)
gives continuity up to the boundary. In the chamber the derivative of
the order \(k\) jet is the curried order \(k+1\) derivative. Continuity
of currying gives its boundary limit, so the convex-domain derivative
extension theorem applies.

`unitaryLieChamberDirectionalJet` evaluates a boundary jet on fixed
directions. Its derivative within the closure follows by composition
with continuous linear evaluation.
