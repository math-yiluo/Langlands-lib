# Projection of a lifted centralizer to the fixed algebra units

Given a lift \(s\) over an ambient unit \(g\), let \(S\) be the subalgebra
fixed by conjugation by \(g\). The image of an element centralizing \(s\)
commutes with \(g\), as does its inverse. The homomorphism
`kpCentralizerUnits` uses these two fixed coordinates to take values in
\(S^\times\). Its composite with the inclusion into the ambient unit group
is the original projection. Membership in its range is equivalent to
admitting a lift that centralizes \(s\).

Continuity follows from continuity of the two unit coordinates of the
projection. To prove openness at the identity, intersect an ambient open
neighborhood with the chart given by the local splitting and its conjugate
by \(s^{-1}\). If a projected point in this neighborhood commutes with
\(g\), then the point and its conjugate by \(s\) have the same projection
and lie in the same chart. Injectivity there implies that the point
centralizes \(s\). The image therefore contains a neighborhood in the
fixed unit group. Translation gives openness everywhere.

This is the fixed algebra version of the centralizer projection in
Wen-Wei Li, *La formule des traces pour les revêtements de groupes
réductifs connexes II. Analyse harmonique locale*, §4.2, pp. 818–820.
