# Two projections of a quotient chart

In the proof of Proposition 4.15.1 of *Le lemme fondamental pour les
algèbres de Lie*, pp. 85–86, Ngô takes a residual quotient after dividing
by lattices. The construction here is a general calculation for such a
quotient, derived from the trivial torsor chart. It provides coordinates
for checking the effect of restricting the chart to a transverse scheme.

Let a flat, locally finitely presented group scheme $G$ act on $Z$ over
$S$. For an object $Q=(P,a)$ over $T$ of the quotient by this left action,
`chartFiberIso_value` computes the map to $Z$ on the fibre of the chart
over $Q$. Under the representation by $P$, it is $a$ followed by projection
from $Z_T$ to $Z$. Indeed the identification with $P$ evaluates the
isomorphism of torsors at the identity. Equivariance over $Z_T$ gives
the formula because the orbit map of the chart takes the identity to its
specified point.

Now take $T=Z$ and $Q$ the chart itself. Fix a test $b:V\to Z$. A point
of the fibre consists of a map $x:V\to Z$ over $S$ and an isomorphism from
the chart at $x$ to the chart at $b$. The equivalence `chartLabel`
identifies this data with $k\in G(V)$, where $V$ is viewed over $S$.
The trivial torsor coordinate $g$ obtained by evaluation satisfies
$x=g\cdot b$, so the label is $k=g^{-1}$. In particular
`chartLabel_smul` proves $k\cdot x=b$. The label commutes with restriction
in $V$ by naturality of the fibre representation, the pullback adjunction
and group inversion (`chartLabel_natural`). The isomorphism is part of the
data, so this argument allows stabilizers.
