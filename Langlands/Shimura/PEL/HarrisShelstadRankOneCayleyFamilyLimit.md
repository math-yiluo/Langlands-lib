# Rank-one Cayley orbital limits for tests depending on a parameter

The module `HarrisShelstadRankOneCayleyLimit` proves the rank-one group
limits for one smooth compactly supported test \(f\) on \(2\times2\) complex
matrices. The trace-normalized orbital integrals through the Cayley images of
the rank-one points are used. The two elliptic sheets minus the split orbit
tend to \(-2\pi f(1)\), and the definite orbit tends to \(2\pi f(1)\), as
\(t\to0^+\). This module proves the same limits for a smooth compactly
supported \(G(A,y)\) on matrices times a real normed space \(Y\). The test is
\(A\mapsto G(A,y)\), and the limits are taken jointly as \(t\to0^+\) and
\(y\to y_0\). The limit values are \(\mp2\pi\,G(1,y_0)\).
`HarrisShelstadRankOneCayleyFamilyLimitStatement` states this for \(Y\) in an
arbitrary universe, and `harrisShelstadRankOneCayleyFamilyLimit` proves it.

The proof pulls \(G\) back to the Lie algebra coordinates \((p,y)\). It
multiplies by a smooth bump in the discriminant \(q_r(p)\) that equals one
for \(|q_r(p)|\le 1/4\) and vanishes for \(|q_r(p)|\ge 1/2\). This makes the
test \(\mathrm{bump}(q_r(p))\,G(\mathrm{cay}_r(p),y)\) smooth in both
variables. Away from \(q_r(p)=-1\) the Cayley map is smooth, and near
\(q_r(p)=-1\) the bump vanishes. The test also has compact support. The
entries of a Cayley image recover \(2(1+q_r(p))^{-1}\,p\), and that factor is
at least one on the support of the bump. So the support lies in a closed ball
times the projection of the support of \(G\) to \(Y\). On an orbit with
\(|q_r|\le1/4\) the bump is one, because \(q_r\) is invariant under the
unitary action. There the orbital integral of the pulled-back test is the
Cayley orbital integral of \(G(\cdot,y)\). For \(0<t<1/2\) the elliptic,
split and definite orbits through the rank-one points satisfy this bound.
The joint limit for continuously differentiable tests,
`tendsto_rankOneOrbitalLimit_contDiff` in
`HarrisShelstadRankOneFamilyLimit`, then gives the result. At the origin the
pulled-back test equals \(G(1,y_0)\).
