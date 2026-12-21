# Conjugating elements on deep cosets for principal transfer

`PacketTable.GLComparison.PrincipalTransportStatement` asserts the implication
from `A.CosetTransport` to `A.CosetDescent`. It gives a sufficient criterion
for the orbital volume comparisons of `LocalPrincipalCosets`. The existence of
levels, the correspondence of orbits and the comparison of local measures
remain hypotheses.

## One rational orbit

Write $i$ for the embedding in a parabolic chart, $G$ for the ambient group
and $M$ for the Levi. Use $x^q=q^{-1}x\theta(q)$, and use the Levi twist
$\tau$ in the corresponding notation on $M$. The tests are the single
coset tests $f$ and $\varphi$ on $G$ and $M$. `Orbit.Meets` records that a
conjugate lies in the nonzero locus of the test.

`Descent.Transports` requires the following data for a central $z$ in $M$
and a pair of rational orbits with representatives $x$ and $y$.

* There is a $t$ with $x^t=i(zy)$. The map $m\mapsto t i(m)t^{-1}$ gives a
  topological isomorphism of their full centralizers from the Levi side to
  the ambient side, carrying the specified Haar measure to the other one.
* For compact open $J$ in $G$ and $U=i^{-1}(J)$ in $M$, the tests are
  constant with values $c$ and $d$ on their respective nonzero loci.
  These loci are stable under twisted conjugation by $J$ and $U$
  respectively. This is the condition `Piece` for each test.
* $f(i(zm))\ne 0$ exactly when $\varphi(m)\ne 0$. Every $q$ such that
  $f(x^q)\ne 0$ belongs to $t i(M)J$.
* The scalar normalizations satisfy
  $$D_x c\,\mathrm{vol}_G(J)=D_y d\,\mathrm{vol}_M(U),$$
  where $D$ is the discriminant multiplier in `Orbit.value`. In particular
  the test values here include any Jacquet and coset weights.

These conditions identify the cosets $mU$ for which $\varphi(y^m)\ne 0$
with the cosets $qJ$ for which $f(x^q)\ne 0$, via $mU\mapsto t i(m)J$.
Indeed $x^{t i(m)}=i(zy^m)$ by the chart laws and centrality. The inverse
image property of $U$ gives injectivity. The condition on $q$ and the
stability of the nonzero locus give surjectivity. This bijection respects
the centralizer actions. The formula `measure_saturatedPiece_eq` in
`BaseChange.Unitary.SaturatedOrbitMass` expresses the quotient measure as
the level volume times the sum of reciprocal stabilizer volumes over the
orbits of these cosets. The isomorphism preserves the latter sum. The
scalar identity then gives equality of the two normalized orbital values.

## Passage to the rows

`A.CosetTransport` uses the levels, finite lists of Levi rows, map of
source indices and central transfer factor law of `A.CosetDescent`.
For each coset separately, `Descent.Pairs` requires a bijection of the
indices of orbits meeting the two tests, with `Descent.Transports` for
each pair at $z=a^n$. The twisted bijection uses the given map on source
indices and includes all Weyl labels. On the ordinary side there is a
bijection for each relevant label. Orbits missing the support contribute
zero. Thus the paired comparisons suffice for the twisted sums over each
fibre and the ordinary sums over each list, including empty lists.

## Origin

The comparison by conjugators and centralizers is adapted from Labesse,
*Fonctions élémentaires et lemme fondamental pour le changement de base
stable*, Duke Math. J. 61 (1990), §2, pp. 521–522, Lemmas 1 and 2 and
the proof of Proposition 3. The present criterion allows distinct levels,
central translates, twists and explicit discriminant multipliers. The
translated tests and the law for transfer factors are motivated by Xu,
*On the cuspidal support of discrete series for p-adic quasisplit Sp(N)
and SO(N)*, arXiv:1504.08364, Appendix C, application of Casselman's
formula, as detailed in `LocalPrincipalCosets`.
