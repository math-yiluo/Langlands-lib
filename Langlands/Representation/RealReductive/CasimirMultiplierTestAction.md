# Casimir multiplier action on bi-\(K\)-finite tests

For each real eigenvalue \(\lambda\) of the compact Casimir on tests,
`casimirWaveAverageOnTests` uses the shift \(b=1-2\lambda\).
The wave generator is \(b-S^{-1}\), where \(S\) is the resolvent of
the sum of squares. On the compact-Casimir eigenspace the generator
is the full Casimir, since the elliptic sum of squares is the full
Casimir plus twice the compact Casimir.

`casimirMultiplierTestAction` combines these shifted averages by the
algebraic direct sum of the compact-Casimir eigenspaces. It is linear
and agrees with the sum of the shifted averages in any finite
eigenspace expansion. The shifted averages commute with both compact
translation actions, so each sends bi-\(K\)-finite tests to
bi-\(K\)-finite tests.

An eigenvector expansion within the original compact orbit span keeps
all summands supported in the same Cartan tube as the input. If the
input lies in the tube of radius \(r\), the output therefore lies in
the tube of radius \(r+\alpha.\mathrm{radius}\).
