# Compactly supported bumps modulo a central subgroup

Let \(H\) be a closed central subgroup of a locally compact Hausdorff
group and let \(\chi\) be a locally constant complex character on \(H\).
In a given open neighbourhood of the identity, choose a nonnegative
compactly supported continuous real function equal to one at the
identity. Its support can be chosen to meet \(H\) only in the kernel of
\(\chi\), since that kernel is open in \(H\).

`exists_centralEquivariantBump` integrates that function along \(H g\)
with weight \(\chi^{-1}\). The argument of `QuotientAverageReal` gives
continuity because the subgroup variables that contribute remain in a
common compact set near each \(g\). Left Haar invariance and centrality
give the right transformation law with character \(\chi\).
At the identity the integral is real and positive, so division by this
value normalizes the function. Its support lies in the saturation of
the chosen open neighbourhood and in a compact set times \(H\).
