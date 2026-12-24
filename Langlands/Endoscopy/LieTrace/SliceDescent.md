# Coset descent from symmetries and a transverse slice

This is a variant of the enlargement and conjugation of cosets in Waldspurger,
*Une formule des traces locale pour les algèbres de Lie p-adiques*, IV.3–IV.6,
pp. 55–59. The argument is formulated for a locally compact topological
abelian group and the vectors \(v_L(x)=(D_i(1_{x+L}))_i\) of `CosetDescent`.
The word slice refers here to a compact patch meeting nearby orbits. No
smoothness or uniqueness of intersection is assumed.

The normalizations \(d_n\) are additive homeomorphisms with \(d_{n+1}=d_1d_n\)
and \(d_n x\to 0\) pointwise. Elements \(g\) of a set \(\Gamma\) of additive
homeomorphisms commute with the normalizations and satisfy
\(v_M(x)=v_{gM}(gx)\) at each compact open level \(M\). `LevelSymmetry`
means membership in \(\Gamma\) and preservation of a specified level.

Fix a natural-number complexity \(r\). At a nonzero \(z\) with \(r(z)=0\),
for each level \(L\) require eventual vanishing of \(v_L(x)\) uniformly for
\(d_n x\) in some neighborhood of \(z\). At a nonzero \(z\) of positive
complexity require that \(A_z=\{w\ne 0:r(w)<r(z)\}\) is open. For every
level \(L\), `SliceAt` requires compact open levels \(M\subseteq L\),
\(E\supseteq M\), \(gE\supseteq M\) with \(g\in\Gamma\), and a compact patch
\(S\) satisfying the following conditions.

* Every point near \(z\) can be moved into \(S\) by a symmetry preserving \(M\).
* For each \(t\in E\), for all sufficiently large \(n\) and every \(s\in S\), a
  symmetry preserving \(M\) sends \(s\) to \(s+d_{n+1}(t+m)\) for some \(m\in M\).
* The image \(d_1^{-1}gS\) lies in \(\{z\}\cup A_z\).

`SliceDescentStatement` asserts the resulting `CosetDescent` recurrence.
This isolates the averaging step. For Lie orbital integrals, finding the
symmetries and the patches and verifying vanishing are separate problems.
