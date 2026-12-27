# Restriction of the ordinary expansion to a semisimple class

`Langlands.Stabilization.OrdinaryRestrictionStatement` compares the
recursive coefficient of Mœglin and Waldspurger (MW), *Stabilisation de
la formule des traces tordue*, vol. 2, VI.5.1–2, pp. 692–694
(`moeglin-waldspurger-2016-twisted-stabilization-2`), with the residual
of Arthur, *A stable trace formula I. General expansions*, §7, pp. 92–96
(`arthur-stable-trace-formula-I`). Here the orbital coefficients of
(7.1)–(7.2) enter the linear form (7.6) via Lemma 7.2. The application is to the
untwisted specialization of MW VI.5.5, p. 697. The comparison is a
consequence of the two expansions under explicit identifications.

Fix an inner occurrence \(i\) of the MW system \(S\) over \(V\), a stable
semisimple class \(O\), and an ordinary test class \(f\). In the ordinary
case \(A\), let \(t\) be the test and let \(P\) be a finite set of
semisimple parts. The identity allows arbitrary \(A,t,P\) satisfying
the hypotheses below. Even at \(V\) itself, obtaining these data for
one MW stable class is a localization problem. The geometric conjugacy
of lifts used by `Part` can group several MW stable classes together.
MW VI.5.1, pp. 692–693, imposes an additional condition on the
transporter. The test \(t\) and the lower linear maps may depend on
\(O\). One must supply the evaluation and matching identities below,
including compatibility of this localization with transfer. There is
no requirement that \(t\) represent \(f\) in a test quotient or that
the full parts in \(P\) have union \(O\).

For \(W\supsetneq V\), extending a test
by units alone does not justify the invariant or lower expansion here.
MW VI.2.3(8)–(9), p. 627, and the remark on p. 629 require a sum over
Levis with weighted orbital integrals on the added places.

* The invariant distribution at \(O\) on \(f\) is the sum over \(P\)
  of the ordinary invariant blocks on \(t\). This is the invariant
  expansion input.
* An injection \(\sigma\) identifies the old proper data with their
  representatives at the new level, with equality of the rational MW
  coefficients and the ordinary weights.
* For every old datum \(j\) there is a linear extension of its lower test
  classes to tests on the auxiliary group at \(\sigma j\). On any lower
  test \(g\) the sum of the lower stable distributions over the classes
  corresponding to \(O\) has the ordinary expansion on that extension.
  This smaller-group hypothesis uses the terms of `lowerFibre` above
  \(P\) for \(\sigma j\) and their stable auxiliary basis values, with
  no weight yet. Each pair has its image index recorded in the fibre.
  `auxiliaryAt` extends the evaluation by zero at all other data. The
  strict decrease in derived dimension is `Term.smaller` at the inner
  occurrence.
* Extension of the lifted transfer of \(f\) matches \(t\) at \(\sigma j\).
  For each new datum, every basis element in the image of a stable
  auxiliary index has value zero on \(t\). These are the transfer
  conditions for the extended test, including the ramified case of
  Arthur §8, Corollary 8.2. The ordinary transfer family satisfies
  `ProperTransfers.Matches`.

These are the inputs of `System.OrdinaryRestriction` and the matching
hypothesis of the statement. The conclusion is
\[
 S.SA(i,O)(f)=\sum_{p\in P}
 \bigl(A.C.\mathrm{invariantBlocks}_p-A.C.\mathrm{properSum}_p\bigr)(t).
\]
For a quasi-split ordinary group, assume `OrbitalLevis.PartComparison` on
each part of \(P\). Two such restrictions to the same \(A,P\) then agree
whenever the two ordinary tests have stably null difference. The two
sets of auxiliary identifications may differ. The result does not supply
the invariant expansion, the smaller-group expansions or local transfer
at exceptional places.
