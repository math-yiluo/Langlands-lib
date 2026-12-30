# Stabilizer masses and the product of two factors

`Langlands.Endoscopy.Tempered.StabilizerProductStatement` gives a
measure comparison used in the ordered orbital calculation of
AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.3–D.4, pp. 185–189. With compact-normalized stabilizers,
the mass in a self-dual additive chart need not be one. This lemma
gives a sufficient geometric condition for the product identity in
`ClassicalOrderedStatement`.

Let \(x,y,z\) be three orbital terms for second countable locally
compact topological groups \(G,L,R\) with Borel measurable spaces.
Suppose the stabilizers \(S,S_1,S_2\) are closed. Require `UnitVolume`
for each term, so its orbital quotient measure is compatible with
the Haar measure giving the largest compact open subgroup of the
stabilizer volume one.

Use finite dimensional spaces \(B,B_1,B_2\) over a nonarchimedean
local field with their module topologies and Borel structures.
Fix a unitary additive character and symmetric nonsingular forms
\(\beta,\beta_1,\beta_2\), with corresponding self-dual additive
measures. For maps \(e,C\) and their two analogues suppose the
`FrameMass` identities hold with constants \(m,b_1,b_2\). For example,
on sufficiently small compact open \(U\subset B\), the stabilizer
measure of the elements lying in \(e(C(U))\) is \(m\) times the
self-dual measure of \(U\), with real volumes viewed in \(\mathbb C\).

Assume there are a topological group isomorphism
\(a:S\to S_1\times S_2\) and a continuous linear isomorphism
\(f:B\to B_1\times B_2\) preserving the forms, with the sum form on
the product. For \(u\) sufficiently close to zero require an element
\(h\in S\) with
\[
 h=e(Cu),\qquad
 (ah)_1=e_1(C_1(fu)_1),\qquad (ah)_2=e_2(C_2(fu)_2)
\]
in the respective ambient groups. Then \(m=b_1b_2\).
