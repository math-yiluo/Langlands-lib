# The real quotient of a finite-level slice in \(L^2\)

Let \(G\) and \(A\) be topological groups, \(\Gamma\subseteq G\times A\) a
subgroup and \(K\subseteq A\) an open subgroup. Write \(X\) for the left
quotient, \(S\) for the clopen slice over \(bK\), and \(Y=\Delta\backslash G\)
for the real quotient of that slice. Equip the quotients with their Borel
measurable spaces. Given a measure \(\mu\) on \(X\), `finiteLevelSliceMeasure`
is the pullback of its restriction to \(S\) along the inclusion of the
subtype. The real quotient measure `finiteLevelRealMeasure` is the pushforward
of this slice measure along `finiteLevelProjection`. Both measures are finite
when \(\mu\) is finite.

Right translation by \(G\times K\) preserves the slice and its complement.
If a translation preserves \(\mu\), its restriction preserves the slice
measure. This follows by pushing forward along the measurable inclusion and
using invariance of the restricted ambient measure. The translation by its
real coordinate on \(Y\) preserves the real quotient measure, since the
projection intertwines these translations.

`finiteLevelL2Pullback` sends a complex \(L^2\)-class on \(Y\) to its pullback
on \(S\) extended by zero to \(X\). Composition with the projection preserves
the norm by the definition of the pushforward measure. Extension by zero
preserves the norm because the ambient \(L^2\)-norm of a function supported
on the slice equals its norm for the restricted measure. The construction
respects almost-everywhere equality and is complex linear.
`finiteLevelL2Pullback_translate` proves that the isometry intertwines the
actions on \(L^2\) given by composition with the corresponding right
translations.
