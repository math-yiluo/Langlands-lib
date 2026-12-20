# The paired Levi operator on a connected summand

AGIKMS §1.10 p. 30 describes the paired isomorphism on the inducing
representation. Remark D.2.2 p. 182 tests on the identity component
while retaining full inducing classes. `LeviOccurrenceDescentStatement` is a
restriction lemma for this comparison. It uses a full Levi automorphism
when one exists and assumes `NaturalOn` for the given extensions.

Let \(H\) be open in the locally profinite group \(M\), and identify the
group \(L\) of connected Levi coordinates with \(H\) by a topological
group isomorphism \(\alpha\). The Haar measure on \(L\) pushes forward to
the restriction of the given Haar measure on \(M\). Let \(w\) be a
topological automorphism of \(L\) inducing the restriction of the full
automorphism \(\theta\). On each full admissible representation \(\tau_c\)
let \(A_c\) intertwine \(\tau_c\) with \(\tau_c\circ\theta\). Assume these
operators commute with every intertwiner on restriction to \(H\).

Write \(R_c=\tau_c\circ\alpha\), using the inclusion of \(H\) in \(M\).
Choose a finite `Splitting` of each \(R_c\) into admissible irreducibles
and a tag \(d(c,i)\) identifying each summand up to equivalence with a
given admissible representation \(\pi_{d(c,i)}\) of \(L\). Every label
must occur. There is no multiplicity restriction.

The conclusion gives one family
\[
 C_d:\pi_d\circ w^{-1}\simeq\pi_d,\qquad
 p C_d=A_c p\quad(p\in\operatorname{Hom}_L(\pi_d,R_c)).
\]
This is the direction of `Lift.act` for \(w\) the Levi automorphism of
the lift. For each \(c\) and each test \(f\) on \(L\), let \(f^0\) denote
the extension by zero of \(f\circ\alpha^{-1}\), written as `cosetTest`
at \(1\). Then
\[
 \operatorname{tr}(\tau_c(f^0)A_c)
  =\sum_i\operatorname{tr}(\pi_{d(c,i)}(f)C_{d(c,i)}).
\]
The compatibility comes from compressing at one occurrence and applying
naturality to maps out of it. The trace formula follows from restriction
of Haar measure and the sum of the diagonal traces in the splitting.
Each occurrence is counted once. Index factors in a packet average
are external to this per-representation identity.
