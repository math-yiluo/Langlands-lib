# The root-character irreducibility criterion for genuine principal series

The module `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityProof`
proves `kpPrincipalSeriesIrreducibility : KPPrincipalSeriesIrreducibilityStatement.{u}`,
Kazhdan–Patterson, Corollary I.2.8. The proposition is stated in the module
`KPPrincipalSeriesIrreducibilityStatement`. Take a nonarchimedean local field \(F\) with a
primitive \(n\)-th root of unity, \(n\neq0\) in \(F\), and \(r\geq1\), and the
parameter-\(c\) cover of \(\mathrm{GL}_r(F)\) with the topology of an open local splitting.
Let \(\omega'\) be a continuous genuine character of a maximal abelian subgroup \(\Omega\) of
the covered torus, with restriction \(\omega\) to the centre of the covered torus. Suppose
that for every positive root \(\alpha=(i,j)\), \(i<j\), the root character
`kpRootPowerCharacter` of \(\omega\) at \((i,j)\) differs from the absolute value character
`kpAbsoluteValueCharacter F` and from its inverse. Then the genuine principal series
`kpGenuinePrincipalSeries` of \(\omega'\) is irreducible.

## Proof

The theorem applies `kpPrincipalSeriesIrreducibility_of_inputs` (module
`KPPrincipalSeriesIrreducibilityReduction`). That theorem derives the statement from three
propositions of the module `KPPrincipalSeriesIrreducibilityInputStatements`. They are
supplied as follows.

1. `KPPrincipalSeriesWeylTranslateStatement` is `kpPrincipalSeriesWeylTranslate` (module
   `KPPrincipalSeriesWeylTranslate`). Under the root condition, genuine principal series
   whose central characters differ by a Weyl twist are isomorphic. The proof reduces to
   adjacent transpositions \(s=(k,k+1)\), and the rank-one case has two branches. If \(s\)
   fixes the central character, which includes the case of a trivial root character at
   \((k,k+1)\), the two principal series have the same central character and are isomorphic
   by `KPPrincipalSeriesCharacter.nonempty_principalSeries_iso` (module
   `KPPrincipalSeriesCentralCharacterIso`). Otherwise the root character is nontrivial. Let \(A\) be
   the regularized intertwiner for \(s\) out of \(V(\omega')\), \(B\) the one for \(s^{-1}\)
   back from the twist, and \(A_2\) the one for \(s\) out of the double twist. Then
   \(B\circ A\) and \(A_2\circ B\) are nonzero scalar multiples of the identity. The first
   identity makes \(B\) surjective and the second makes \(B\) injective, so \(B\) is an
   isomorphism.
2. `KPPrincipalSeriesEndomorphismStatement` is
   `kpPrincipalSeriesEndomorphism_of_weylTranslate kpPrincipalSeriesWeylTranslate` (module
   `KPPrincipalSeriesEndomorphismReduction`). Under the root condition, the endomorphisms of
   the genuine principal series form a space of rank one. The reduction applies item 1 to move
   the coordinate characters of \(\omega\) into standard position, where equal characters form
   consecutive blocks. It then computes the endomorphisms by a reduction to the standard Levi
   of these blocks (`KPLeviReductionEndomorphism`) and by the block case
   (`KPBlockCaseEndomorphism`). Some root characters may be trivial, so \(\omega\) need not
   be regular.
3. `KPPrincipalSeriesQuotientJacquetStatement` is `kpPrincipalSeriesQuotientJacquet` (module
   `KPPrincipalSeriesQuotientJacquetProof`). A nonzero genuine quotient of a genuine
   principal series has a nonzero Jacquet module for the covered Borel subgroup.

The reduction runs as follows; its page gives the details. Let \(W\) be a proper invariant
subspace of \(V=V(\omega')\). By item 3, \(V/W\) has a nonzero Jacquet module. The
geometric-lemma filtration of the Jacquet module of \(V\) and Frobenius reciprocity then give a
nonzero map from \(V/W\) to \(V(\omega_2')\). Here \(\omega_2'\) is a continuous genuine
character of \(\Omega\) whose restriction to the centre is a Weyl twist of \(\omega\). By
item 1, \(V(\omega_2')\) is isomorphic to \(V\).
The resulting endomorphism of \(V\) is nonzero and vanishes on \(W\). By item 2 it is a
nonzero scalar, so \(W=0\).

## Relation to the source

Kazhdan and Patterson (Corollary I.2.8, printed p. 71, PDF p. 38) obtain the isomorphisms of
item 1 from Theorem I.2.6. They embed a nonzero subrepresentation into every Weyl translate
and compare coinvariants by Lemma I.2.7 and Proposition I.2.1. The proof here passes through
the quotient \(V/W\) instead, and uses the rank-one endomorphism space of item 2. With
item 2, the argument rules out a nonzero proper invariant subspace \(W\) also when the central
character \(\omega\) is not regular.

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
[doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770).
