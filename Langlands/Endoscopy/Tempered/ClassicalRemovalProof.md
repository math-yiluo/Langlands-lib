# Connected scalar removal for the paired operators

`Langlands.Endoscopy.Tempered.classicalRemoval` proves
[`ClassicalRemovalStatement`](ClassicalRemovalStatement.md) at all thirty
universe levels. The scalar comparison comes from AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Theorem D.2.1 (pp. 181–182) and its proof in §D.4 (pp. 188–189).
The key point is that the product identity determines the generic action on
the **full** fixed family, while proportionality concerns the **selected**
connected family.

## The generic action before selection

Let \(J\) be the fixed classes of \(L\) under the Levi action of \(w\).
`SmoothStrong` supplies a generic index \(b\) of `L.select pick`. The
fixedness hypothesis makes it a selected fixed class, whose image under
`ix` witnesses that \(J\) is nonempty. We can therefore apply
[`classicalGenericAction`](ClassicalGenericActionProof.md) to the weighted
Levi identity on all of \(J\). Its last conclusion gives a criterion for
\(T_a=P.\mathrm{map}(A_a)\circ R_a\) to fix every generic summand in
\(\Delta_a\).

Fix \(a\in J\) such that the induction of \(\pi_a\) has a nonzero
Whittaker functional. Write \(\pi_a^w=w.\mathrm{act}(\pi_a)\).
The inflation of \(\pi_a^w\) is smooth. Indeed, an open subgroup fixing
\(A_a v\) in the inflation of \(\pi_a\) fixes \(v\) in the twisted
inflation by equivariance and injectivity of \(A_a\).

Apply `bruhatHeredity` to both representations. Writing \(W_M\) and \(W_G\)
for the respective Whittaker functional spaces, we get the equivalences
\[
 W_M(\pi_a) \simeq W_G(I_P(\pi_a)),\qquad
 W_M(\pi_a^w) \simeq W_G(I_P(\pi_a^w)).
\]
The first detects a nonzero Levi functional, so Levi multiplicity one and
the Jacquet hypotheses apply at \(a\). Precomposition with \(A_a\), the
inverse of `Whittaker.functionalsCongr (A a)`, identifies \(W_M(\pi_a)\)
with \(W_M(\pi_a^w)\). Composing with the second equivalence shows that
both induced spaces of functionals have dimension one. These dimensions,
smoothness, the Jacquet values and the Whittaker equation give the required
`FixesGeneric` on the full family.

## The connected comparison

A selected occurrence \((b,i)\) maps to \((\mathrm{ix}(b),i)\). The
splitting, inclusion of the summand and operator at \(b\) are precisely
those at \(\mathrm{ix}(b)\). Evaluating the full `FixesGeneric` equation
therefore gives the equation on the selected occurrence, with no change
of vector or inclusion. This step requires no injectivity of `pick`.

Finally, apply [`connectedRemoval`](ConnectedRemovalProof.md) to
`L.select pick`, specializing smoothness and Levi multiplicity one at
`pick b`. The selected operator sum \(F\) has one term per selected fixed
class with coefficient one. The weights \(c_a\) have already served in
the Levi identity. The generic coefficient of \(F\) is one, so the regular
test applied to the assumed proportionality gives \(1=z\cdot 1\).
Thus \(z=1\), the weighted character on the second group equals \(F\)
on matching tests, and there is a nonzero test \(f\) with \(F(f)=1\).
The regular test and proportionality are hypotheses for these selected
distributions. Identifying them with distributions obtained by restriction
from a disconnected group is a separate comparison.
