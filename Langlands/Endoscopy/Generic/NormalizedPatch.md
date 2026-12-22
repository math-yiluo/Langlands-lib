# Normalization of an orbital distribution on shrinking cells

`NormalizedPatchStatement` combines the small subgroup calculation of
`ExponentialVolumesStatement` with `OrbitPatchLiftStatement`. It supplies a
local normalization for the regular orbit tests in the generic packet
argument of AGIKMS, Theorem D.1.2 and Appendix D.3.

Use the local field, finite dimensional space \(Y\), embedding \(i\), group
\(G\), representation \(\rho\), exponential chart \(e\), nilpotent point
\(x\), commutator \(d=[x,-]\) in these coordinates, and compact open
additive subgroup \(L\) of `ExponentialVolumesStatement`. Assume the orbit
map has a local section continuous at \(x\), taking \(x\) to the identity.
Suppose `QuotientOrbital` presents \(R\) using the bi-invariant Haar
measure \(\mu\) on \(G\).

There is a positive \(r\) such that \(rR\) is still a quotient orbital
distribution for \(\mu\). Fix any compact open additive subgroup \(B\)
of \(Y\) satisfying
\[
 d^{-1}(sB)=sL+\ker d \qquad (s\in F^\times).
\]
For every sequence \(t_n\) in \(F^\times\) tending to zero, \(rR\) satisfies
`OrbitPatch` on the cells \(x+t_nB\), with radii `dilationRadius` of \(t_n\)
and dimension \(\dim_F\operatorname{im} d\). This includes a compatible
quotient integral and eventual compact open subgroups representing the
pieces of the orbit in the cells, with the two specified Haar volume powers.
The measures witnessing `OrbitPatch` may use a different normalization of
group Haar measure.
