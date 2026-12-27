# Proof of the integral torus correction in the change of diagram

`Langlands.Endoscopy.Weighted.diagramWeylChange_of` derives
[`DiagramWeylChangeStatement`](DiagramWeylChange.md) from
[`DiagramWeylQuotientStatement`](DiagramWeylQuotient.md) and
[`DiagramIntegralWeylStatement`](DiagramIntegralWeyl.md). The statement is the
change of diagram in Waldspurger, *A propos du lemme fondamental pondéré tordu*,
§5.2, pp. 149–150.

Given a geometric Weyl move \(A\) of an unramified diagram \(Q\), the three parts of
the conclusion are obtained as follows.

1. Compatibility of the changed projection is the first part of
   `DiagramWeylQuotientStatement` applied to \(A\).
2. `DiagramIntegralWeylStatement` applied to \(Q\) gives integral covers \(M\) and
   \(N\) and integral lifts of every geometric Weyl move for these covers.
   In particular, lifts of \(A\) exist.
3. For every choice \(I\) of integral lifts, `I.Change` holds by
   `DiagramWeylChange.change`, proved in
   [`DiagramWeylChangeIdentities`](DiagramWeylChangeIdentities.md).

The theorem `Langlands.Endoscopy.Weighted.diagramWeylChange` applies
`diagramWeylChange_of` to the proofs
[`diagramWeylQuotient`](DiagramWeylQuotientProof.md) and
[`diagramIntegralWeyl`](DiagramIntegralWeylProof.md). Thus the correction
holds for every integral lift, independently of the lifts supplied by the
existence argument.
