# Admissibility of unramified principal series and their subquotients

Let `B : PrincipalSeries.BorelData G` be a Borel datum of a nonarchimedean topological
group \(G\): a Borel subgroup \(P = M U\) with torus \(M\) and unipotent radical \(U\),
and a compact open level of \(G\). For an unramified character \(\chi\) of \(M\),
`B.principalSeries χ` is the normalized smooth induction from \(P\) to \(G\) of \(\chi\),
inflated through the projection \(P \to M\).

The module proves that the principal series and each of its subquotients are
admissible. This is the admissibility hypothesis under which Casselman's theorem on
elementary traces applies to the constituents of a principal series in the proof of
Proposition 7 of J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le
changement de base stable*, Duke Math. J. 61 (1990), p. 525.

## Statements

- `PrincipalSeries.BorelData.exists_compact_le B H`: every open subgroup \(H\) of \(G\)
  contains a compact open subgroup, namely \(H \cap K\) for the compact open level \(K\)
  of `B`. It is closed (being an open subgroup) in the compact set \(K\), so it is compact.
- `PrincipalSeries.BorelData.isAdmissible_principalSeries hproj χ`: assume \(G\) is locally
  compact, the quotient `Induction.LeftQuotient B.borel.P` (that is, \(P \backslash G\))
  is compact and the projection \(P \to M\) is continuous (`hproj`). Then
  `B.principalSeries χ` is admissible.
- `PrincipalSeries.BorelData.isAdmissible_of_isSubquotient hproj χ V hV`: under the same
  assumptions every subquotient \(V\) of `B.principalSeries χ` is admissible.

## Proofs

For the principal series, the Library's
`ClosedSemidirect.LaurentTwist.isAdmissible_normalizedInduction` states that the
normalized induction along a triple with compact quotient \(P \backslash G\),
continuous projection and trivial inflation character is admissible when the induced
representation of \(M\) is. Here the inflation character of `B.trivialRadical` is trivial
by definition, and the one-dimensional representation of \(\chi\) is smooth and
admissible: its space of fixed vectors under any open subgroup is a subspace of
\(\mathbb{C}\), hence finite-dimensional.

For subquotients, the Library's
`SmoothRep.isAdmissible_of_subquotient_of_compactOpenCofinal` passes admissibility to
subquotients as soon as compact open subgroups are cofinal among the open subgroups,
which is `exists_compact_le`.
