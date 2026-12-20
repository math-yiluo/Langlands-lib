# Support and invariance of quotient orbital integrals

`quotientOrbits` proves `QuotientOrbitsStatement`. Its main step,
`QuotientOrbital.descend`, works with a single continuous action and a
compatible quotient measure. It does not require the orbit to be closed.

## One orbit

Write \(S=\operatorname{Stab}_G(x)\) and let \(\nu\) be the measure supplied
by `QuotientOrbital`. The quotient topology makes
\(p(Sa)=a^{-1}x\) continuous. Pulling back the characteristic function of
a compact open set \(U\) gives the indicator of \(p^{-1}U\). Its assumed
integrability gives \(\nu(p^{-1}U)<\infty\). By `CompactOpenExhaustion`,
every compact set lies in a compact open additive subgroup, so the
pushforward \(p_*\nu\) is finite on compact sets. The conclusion retains
\(\nu\) itself, its nonvanishing from compatibility and the original
integral formula on Schwartz–Bruhat tests.

Tests vanishing on the orbit closure integrate to zero. Conversely, if
an orbit point lay outside the distribution's support, it would have a
compact open neighborhood disjoint from the support. Its preimage under
\(p\) is nonempty and open. By `IsCompatible.isOpenPosMeasure` it has
positive measure, which is finite by the preceding argument. The integral
of the characteristic function would therefore be nonzero, contradicting
vanishing on tests that are zero on the support. Closedness of the support
now identifies it with the orbit closure.

Right translation by \(g^{-1}\) preserves \(\nu\) and satisfies
\(p(Sag^{-1})=g\,p(Sa)\). A change of variables proves invariance of the
distribution. When the orbit is locally closed, it is locally compact and
inherits second countability. Push \(\nu\) forward along \(p\) with values
in the orbit subtype. Compact sets there have compact images in the
ambient space, giving finiteness on compact sets. The same translation
identity gives invariance of this measure and the pushforward integral
formula gives `InvariantOrbital`.

## The germ model

`GermModel.totallyDisconnectedSpace` uses continuous injective coordinates
in a finite product of the local field. Together with the finite-dimensional
topology results this allows descent for all regular and lower terms.
Choosing the quotient data for the regular indices gives `GermModel.Orbital`.
Each regular orbit is the intersection of the closed set \(N\) with the
open complement of its closed remainder in \(N\), so it is locally closed.
Every other orbit is disjoint from it and lies in that closed remainder.
The support equality puts all the other supports there too, excluding the
chosen representative. Lower orbits require no local closedness hypothesis.
