# The finite-place fiber in local block-swap coordinates

Shahidi’s integral uses the argument \(w_{m,n}u'(x)g'_v\) at the finite place. Here
\(g'_v\) is the component of \(u'(Z)g\), with the rank reindexed from \(r+t+2\)
to \((r+1)+(t+1)\). The adelic argument outside \(v\) is fixed by the base point
\(Wu'(Z)g\). The element `padicBlockSwapAway` has precisely those components and
has identity component at \(v\).

The proof uses the additive law for \(u'\) and the component formulas for the
inclusion `blockAt`. The insertion of \(x\) leaves every component away from
\(v\) equal to the base point and gives \(w_{m,n}u'(x)g'_v\) at \(v\). Adelic
extensionality then gives the identity before applying the twisted section.

The determinant of the local Weyl element has norm one because the element
and its inverse are integral. The local upper unipotent has determinant one
by triangularity. Multiplicativity therefore gives
\(c(s,w_{m,n}u'(x)g'_v)=c(s,g'_v)\) for the determinant character
`determinantTwist`.

The equality of the completion and canonical p-adic topologies identifies
their Borel structures and carries the additive Haar condition to the
canonical topology on matrices. The measure \(\mu_v\) of the adelic fiber
gives the integral matrices volume one. For an additive Haar measure \(\mu\)
in those same coordinates, Haar uniqueness gives
\(\mu_v=\rho\,\mu\) with \(\rho>0\). The definition
`padicBlockSwapMeasureRatio` takes \(\rho\) to be the ratio of \(\mu_v\)
to \(\mu\) in this order.

The coordinates are those of Shahidi, *Fourier transforms of intertwining operators
and Plancherel measures for GL(n)* (1984), (0.1), p. 72. This is the change of
coordinates for a finite-place factor in Mœglin–Waldspurger, *Le spectre résiduel
de GL(n)* (1989), §II.1 and Lemma III.1.
