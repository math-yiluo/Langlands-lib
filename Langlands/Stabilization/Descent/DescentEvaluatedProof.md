# Transfer and mass on the same descent row

`descentEvaluated` proves `DescentEvaluatedStatement`. It connects the
vanishing and first evaluation in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.6.9–10 and VII.7.1–2, pp. 857–873,
with the mass calculation in VII.7.10–16, pp. 900–916. The theorem gives
the two inputs `Row.First` and `Row.Ratio` on one row, conditional on the
named intermediate statements and `DescentEvaluated.Realized`.

Write \(J=\texttt{Classes}\ M\), \(D\) for the lift set and \(P_0\) for
the homogeneous subgroup of the presentation. `DescentObstructionStatement`
applied to the presentation, pairings and bounds gives a finite index for
the joint image of the three maps, equal to \(|P_0|\). The group isomorphism
in `Realized` identifies this order with \(|Y.P|\). Thus `DescentMassStatement`
applies at the very same three maps and gives `Row.Ratio`, the reciprocal
local index for the profile scalar and nonvanishing of the connected
Tamagawa number at each lift.

Reindex the transfer factors along the equivalence \(e:J\simeq Y.J\).
In \(\mathbb C\) write \(\Delta=\sum_{j\in J}Y.\delta(e(j))\) and let \(\Phi(W)\) denote
`descentAverage` of the auxiliary summands at \(W\). The first evaluation is
\[
 \Delta\,Y.f=\frac{|Y.P|}{|D|}\,\Phi(W)
\]
for all sufficiently large \(W\). Use `DescentPresentedStatement` with
the topological group structure on the row's stabilizer supplied by
`Realized`.

* If \(D\) is empty, a nonzero \(\Delta\) would give a rational class
  by the obstruction criterion with the factor comparisons and recovery
  data. The realization would then supply a lift. This proves the separate
  assertion \(\Delta=0\) and gives the first evaluation since \(\Phi(W)\)
  is an empty sum. Division in \(\mathbb C\) takes value zero at a zero
  denominator in Lean.
* If \(D\) is inhabited and \(J\) is empty, the factor sum is empty and
  the presented vanishing assertion gives \(\Phi(W)=0\) at every level.
* If both are inhabited, `Transfers` supplies matching tests. Use the
  transfer identity for \(Y.f\) and intersect the eventual local comparisons
  with the two eventual character identities. The presented evaluation
  gives the displayed formula after identifying \(|P_0|\) with \(|Y.P|\)
  and reindexing the sum.

Multiplicativity of \(\omega\) combines the character identities to give
\(Y.\mathrm{weight}(W,d,u)=\omega(s(W,d,u)b(W,d))\) for all sufficiently
large \(W\), in the order of VII.7.16. Finally, at **any** supplied level,
\(\Phi(W)\ne0\) forces equality of the two stabilizer characters and gives
an element of \(J\) by the presented result. Transport along \(e\) gives
an element of the row's index set.
