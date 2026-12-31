# Adjoint tests on lines through a height wall

This internal criterion concerns the regularity assertion in Arthur,
*The Endoscopic Classification of Representations*, §2.3,
Proposition 2.3.1. It combines the two-step return identity from
(2.3.9) for one ordered pair with a compact-picture adjoint calculation.
It uses the quotient in (2.3.8).

Write \(A_s=J_{Q|P}(s)\), \(B_s=J_{P|Q}(s)\), and \(r_s,r'_s\) for the
corresponding normalizing factors. `SameLeviFamily.LineAdjointTests` on
a curve \(\sigma\) requires both scalar factors on the curve to be
meromorphic at zero. In flat pictures based at \(\sigma(0)\) it also
requires linear maps \(e,f\) from the source and target sections to
complex inner product spaces, with \(f\) injective. At a set of nonzero
parameters \(z\) accumulating at zero, with \(s=\sigma(z)\), one has
\[
  |r_s|=|r'_s|,\qquad
  \langle f(A_s x), f(y)\rangle=\langle e(x),e(B_s y)\rangle
\]
for all \(x,y\) in these pictures. The condition does not require
completion of either space.

`hasNormalizedEntryAt_of_heightWall_adjoint` treats a family of
unramified twists of a smooth representation of a closed Levi, with
open kernel of the height map. It assumes meromorphic continuation and
realization by the integrals, `HeightData` for both parabolics, a
`HeightWall` with form \(L\) for the forward entry, and constancy of
both scalar factors on fibres of \(L\). It uses the identity
\[
  B_s A_s = r'_s r_s\,\mathrm{id}
\]
on a dense subset of the full parameter space. It assumes
`LineAdjointTests` on \(\sigma(z)=t+zv\) for a dense set of real
directions \(v\). The conclusion is a normalized entry from \(P\) to
\(Q\) at \(t\).

## Restriction of the return identity

`MeromorphicOn.entry_domain` gives one entire denominator for the entry
on each ordered pair. Where this denominator is nonzero, division of
the finite flat expansion gives `HolomorphicEntryAt`. A curve avoiding
its zeros near zero on a punctured neighborhood satisfies `AlongCurve`.

By `dense_transverse_at_one`, the directions for which \(L(v)\ne0\)
and both denominators are nonzero at \(t+v\) form a dense open set.
Intersect it with the dense set for the adjoint tests. The restrictions
of both denominators to each resulting line are nonzero on a punctured
neighborhood of zero. The scalars are also analytic on the line there
after shrinking the neighborhood. At each of these points they are
analytic in the full space by composing the restricted functions with
\(s\mapsto (L(s)-L(t))/L(v)\) and using constancy on fibres.

The two sides of the return identity are now holomorphic entries at
each such point. They agree there by `HolomorphicEntryAt.eq_of_frequently`
applied to the dense subset in the full space. This step allows for a
line disjoint from that subset.

## Removal of the pole

`AlongCurve.meromorphic` gives the two meromorphic entries on the line.
Transport of the return identity to the flat pictures cancels the
intermediate fibre equivalences. `CompactTesting.AdjointTests.bounded`
then gives separating bounded tests for the normalized forward entry
on the line. Finally `hasNormalizedEntryAt_of_heightWall` extends the
quotient in the full space. The geometric, scalar, adjoint and return
hypotheses remain to be checked in applications.
