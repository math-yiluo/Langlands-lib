# Regular stable orbital matching for Kottwitz's test functions

## Regularity at one place

`IsRegularAtPlace c w x` tests the characteristic polynomial of the matrix
of \(x \in G(\mathbb Q_p)\) at the single place \(w\) of the CM field \(K\)
above \(p\). The unramified chart `c` supplies this matrix over \(K_w\) through
`chartEquiv`. The predicate requires the polynomial to be separable.
`IsRegularSemisimple C x`, used below for the geometric chart `C`, requires
separability in every geometric matrix component.

`RegularAtPlaceRationalStatement` expresses the connection for the image of
a rational point \(g \in G(\mathbb Q)\). In positive rank, the matrix
polynomial at \(w\) is the extension to \(K_w\) of the reduced characteristic
polynomial of \(g\) over \(K\). A nonzero discriminant over \(K_w\) implies a
nonzero discriminant over \(K\). Every embedding used by a geometric chart at
any prime \(p'\) preserves that nonvanishing. The rank-zero matrix polynomial
is \(1\). This gives the regularity test for rational classes in the stable
sum of Kottwitz, Lemma 4.1 (printed p. 660) and (5.1)–(5.2) (pp. 661–663).
In (5.1), a contributing prime-to-\(p'\) orbital integral meets the finite
test's support. If that support is regular at a place above an auxiliary
prime, geometric conjugacy at that prime preserves the relevant
characteristic polynomial and transfers the test to the rational
representative. The same discriminant argument applies at the real place,
where Kottwitz begins Lemma 3.1 with the regular case (pp. 658–659).

## Matching on charts

`RegularStableOrbitalMatchingIdentity B` uses `StableOrbitalMatchingAt B gamma`
for each `gamma` with `IsRegularSemisimple D.geometric gamma`. It retains the
unramifiedness of \(K\) at \(p\) and positivity of the Frobenius power \(j\)
from `StableOrbitalMatchingIdentity`. The pointwise clause includes the
existence of representatives, integrability of the orbital integrands, the
equality of signed ordinary and twisted stable orbital sums for \(f_j\) and
\(\phi_j\) with the specified measures, and ordinary vanishing off the
norms. Kottwitz uses this equality in §5, pp. 662–663. Labesse gives the local
matching convention in §2, pp. 520–522, with Proposition 3 for elementary
functions, and the spherical fundamental lemma in §6, Theorem 10,
pp. 528–529.

`ChartRegularStableOrbitalMatching` quantifies over each positive \(j\) and
the test data and spherical base changes at \(j\) for the given chart and
embedding. `RegularStableOrbitalMatchingOn` requires that predicate at every
chart in a chosen `ChartFamily` and every embedding
\(\mathbb C \to \overline{\mathbb Q}_p\).
`RegularStableOrbitalMatchingOnSplitStatement` is the family formulation of
`SplitChartRegularStableOrbitalMatchingStatement`. Membership in
`ChartFamily.splitAbovePrime` means each place of \(E\) above \(p\) splits in
\(K\). These declarations state the regular identities using the hypotheses
of the local test data.

## Sources

- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108 (1992), 653–665. §3, Lemma 3.1,
  printed pp. 658–659, §4, Lemma 4.1, p. 660, and §5, (5.1)–(5.2),
  pp. 661–663. Source `kottwitz-1992-lambda-adic-simple-shimura`,
  SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le
  changement de base stable*, Duke Math. J. 61 (1990), 519–530. §2 and
  Proposition 3, printed pp. 520–522, and §6, Theorem 10, pp. 528–529.
  Source `labesse-1990-fonctions-elementaires`,
  SHA-256 `ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
