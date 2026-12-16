# Recognizing a single wall from a connected constituent

In a connected ambient group let \(C\) be a real Cartan root triple with a
compact inverse Cayley Cartan. Let \(Q\) have the split part of the original
Cartan and write \(M\) for its zero Levi. Let \(\lambda\) be a Harish-Chandra
parameter on the inverse Cartan, singular precisely on the inverse root pair
\(\pm\beta\). Write \(S\) for the roots with strictly positive pairing.

`RealCartanRootTriple.hasOnePairWallSeries_of_connectedConstituent` recognizes
an irreducible discrete series \(\delta\) on \(M\) from the following data.

* Its restriction to \(H=M^\circ\) contains an isometrically embedded discrete
  series of parameter `wallLeviConnectedParameter` for the component slice
  measure. Both representations use the same Hilbert universe.
* If the central coroot sign \(c\) lies outside \(H\), some nonzero vector of
  \(\delta\) has eigenvalue `wallResidualSign S β lam` under \(c\).

The conclusion is `Q.HasOnePairWallSeries δ`. With the full real points
hypothesis, `hasCayleyDecomposition_of_connectedConstituent` gives the
transformed decomposition at exponent zero by
`ParabolicPair.hasCayleyDecomposition_of_wallSeries`.

## Proof

The argument derives the recognition criterion from `CayleyLeviConnectedSeries`,
`CayleyLeviStabilizer` and finite-index induction. The two choices of root sign
extend \(S\) to positive systems by the generic compact root wall construction.
If \(c\in H\), `wallLeviConnectedSeries_sign` computes its action from the
parameter. Otherwise the unitary Schur lemma makes the given eigenvalue the
scalar on the whole representation. Unitarity follows from the discrete series
hypothesis since the zero group of \(M\) is all of \(M\).

The general lemma `HilbertRepresentation.exists_centralInvolutionModel_of_embedding`
uses the embedding \(j\) to verify compatibility of the scalar with the subgroup
representation and that it squares to one. On \(U=H\langle c\rangle\), the two
forms \(h\) and \(hc\) of an element show that \(j\) still intertwines. The
absence of nonzero conjugate intertwiners outside \(U\) implies irreducibility
of induction by `isTopologicallyIrreducible_finiteIndexInducedAction`. For the
wall series this absence follows from `wallLeviConnectedSeries_intertwiner_eq_zero`.

For a finite normal quotient \(M/U\), the bounded operator
`HilbertRepresentation.finiteIndexFrobeniusSum` sums the maps
\[
  f\longmapsto \delta(r_q^{-1})j(f(q)),\qquad q\in M/U,
\]
where \(r_q\) represents \(q\). For a bounded subgroup intertwiner, right translation permutes the sum and the
induction cocycle cancels the change of representatives. The corrected
identity-coordinate inclusion recovers \(j\), so the sum is nonzero for the embedding used here. The
isometric equivalence follows from
`exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner` for the two
irreducible unitary actions. This gives the model required in `IsWallLeviSeries`.
