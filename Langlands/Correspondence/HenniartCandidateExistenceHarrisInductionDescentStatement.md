# Henniart candidate existence from geometry, regular induction and stable descent

`Langlands.Henniart.CandidateExistenceHarrisInductionDescentStatement`
gives the finite-quotient candidate of Henniart (2000), Theorem 3.1 and
§§3.7–3.8, under three global inputs. It has the same conclusion as
[`CandidateExistenceRestrictedCyclicStatement`](HenniartCandidateExistenceRestrictedCyclicStatement.md)
and keeps three of that statement's six hypotheses, at the same universe
levels and in the same order.

## Global inputs

1. `Harris1998Theorem12CuspidalMultiplicityStatement`, at universe levels
   `{0, uP, uP}`: Harris's Theorem 1.2 in the form with multiplicity of
   Henniart (2001), §5.5. It concerns a cuspidal class of rank
   \(n\geq 2\) over \(F=F^+I\), where \(F^+\) is totally real of even degree
   and \(I\) is imaginary quadratic. The class is conjugate self-dual with
   regular algebraic highest weight. The weights at each complex embedding
   are at distance at least two. The class has a supercuspidal component at
   a finite place whose residue characteristic splits in \(I\). For each
   prime \(\ell\) and supplied coefficient comparison, the statement gives a
   semisimple \(\ell\)-adic Galois representation of rank \(an\) with
   \(a\geq1\) and \(L(R_v,s)=L(\pi_v,s+(n-1)/2)^a\) at almost all finite
   places, with geometric Frobenius.
   [Theorem 1.2 with multiplicity](../Galois/Harris1998MultiplicityStatement.md)
2. `RestrictedCyclicRegularInductionStatement`, at `{0, 0, uP, uP}`: a
   cuspidal weak induction for the regular orbit in a prime-degree cyclic
   extension of a CM base field. The base field is CM; the extension is a
   number field, Galois of prime degree over it. The class over the
   extension has unitary central character and is weakly induced from a
   unitary Hecke character. It has
   supercuspidal components at the two unique places over a conjugate
   auxiliary pair. Every nonidentity Galois conjugate has a supercuspidal
   component at the distinguished place inequivalent to the original
   component, and the class is stable under no such element. This is a
   restriction of Arthur–Clozel, Chapter III, Theorem 4.2(e) with
   §§6.2–6.4.
   [Restricted regular induction](../Automorphic/Unramified/RestrictedCyclicRegularInductionStatement.md)
3. `RestrictedCyclicStableDescentStatement`, at `{0, 0, uP, uP}`: a
   cuspidal weak descent of the same rank for a Galois-stable class with
   unitary central character, supercuspidal at the two unique places above
   the conjugate auxiliary pair in the prime-degree cyclic extension of CM
   fields. This is a restriction of Arthur–Clozel, Chapter III,
   Theorem 4.2(d), and is the singleton descent of Henniart (2001),
   §§5.9–5.12.
   [Restricted stable descent](../Automorphic/Unramified/RestrictedCyclicStableDescentStatement.md)

These are Harris's geometric input and the two Arthur–Clozel inputs of
Henniart's global argument; the last two are restricted to the cuspidal
classes that arise in the Library's reconstruction of Harris's
Proposition 4.8. This file takes them as hypotheses and does not prove
them. For the third, the module
`Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentReduction`
proves (`restrictedCyclicStableDescentReduction`) that
`RestrictedCyclicStableDescentStatement` follows from the local matching of
cusp forms for a Galois-stable supercuspidal representation,
`Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingStatement`, the
local input at the auxiliary place of the twisted simple trace formula
argument; its page gives the sources.
[Stable descent from local matching](../Automorphic/Unramified/RestrictedCyclicStableDescentReduction.md),
[Local matching of cusp forms](../BaseChange/TwistedSupercuspidalCuspFormMatchingStatement.md)

## The three hypotheses that are absent

`CandidateExistenceRestrictedCyclicStatement` has three further hypotheses,
and the Library proves each of them without premises:

- `RestrictedCyclicWeakBaseChangeSupercuspidalStatement`, restricted
  supercuspidal descent, is proved by
  `Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeSupercuspidal_by_pairOrders`
  from the cofinite pair Euler matching and the gamma orders of unitary
  supercuspidal self-pairs.
  [Supercuspidal descent from the pair gamma orders](../Automorphic/Unramified/CyclicSupercuspidalDescentPairOrders.md)
- `RestrictedTowerBaseChangeHeckeComponentStatement`, the restricted tower
  comparison of Hecke components, is proved by
  `Langlands.Automorphic.Unramified.restrictedTowerBaseChangeHeckeComponent`,
  which applies the reduction of the tower comparison to the adjacent-step
  comparison of local constituents. In the Library's reconstruction of
  Harris (1998), Proposition 4.8, this comparison supplies the distinctness
  of the auxiliary local supercuspidals in the prime branch; its statement
  is derived from Arthur–Clozel, Chapter III, Theorem 5.1, and Chapter I,
  Theorem 6.2(a).
  [Restricted tower comparison](../Automorphic/Unramified/RestrictedTowerBaseChangeHeckeComponentProof.md)
- `RestrictedCyclicWeakBaseChangeComplexPlaceStatement`, the restricted
  complex-place comparison, is proved by
  `Langlands.Automorphic.Unramified.restrictedCyclicWeakBaseChangeComplexPlace`
  from the restricted complex-place compatibility of weak lifts.
  [Restricted complex-place comparison](../Automorphic/Unramified/RestrictedCyclicWeakBaseChangeComplexPlaceProof.md)

All three are proved at arbitrary universe levels, in particular at
`{0, 0, uP, uP}`. Since `CandidateExistenceRestrictedCyclicStatement` is
proved by `Langlands.Henniart.candidateExistenceRestrictedCyclic`,
supplying these three proofs to it gives the present statement. The
resulting implication takes the three global inputs listed above as
hypotheses.

The statement
[`CandidateExistenceHarrisInductionDescentTowerStatement`](HenniartCandidateExistenceHarrisInductionDescentTowerStatement.md)
has the same conclusion and keeps the tower comparison as a fourth
hypothesis; the present statement follows from it by supplying
`restrictedTowerBaseChangeHeckeComponent`.

## Candidate

The conclusion is `CandidateExistenceStatement` at universe levels
`{uK, uW, uV, uE, uQ}`. For each homomorphism \(q\) from a \(p\)-adic
field's absolute Galois group to a finite group, it gives an integral linear
equivalence between submodules of the unitary Weil and supercuspidal
lattices. The Weil domain contains the full finite-factoring submodule for
\(q\). The equivalence satisfies `LatticeMap.HenniartProperties`, including
the isometry and degree and basis comparisons, rank-one and determinant
normalization by geometric reciprocity, compatibility with duals and the
specified twists, and equality of the pair \(L\)- and
\(\varepsilon\)-factors under the stated local normalizations. The number
fields use universe `0`. The local field, Weil carriers, local
supercuspidal carriers, local-constant assignments and finite target group
have independent universe parameters. The global presentation and geometric
representation carriers share the parameter `uP`, which appears only in the
hypotheses. The construction and its normalizations are described with the
restricted cyclic statement.
[Restricted cyclic candidate](HenniartCandidateExistenceRestrictedCyclicStatement.md),
[Single-field construction and normalizations](HenniartCandidateExistenceExactStabilizerSpacedTCReductionStatement.md)

## Registered sources

- Henniart (2000), `henniart-2000-simple-proof`,
  SHA-256 `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
  Theorem 3.1 with §§3.3–3.8, printed pp. 448–451 (PDF pp. 10–13).
- Harris (1998), `harris-1998-local-langlands`,
  SHA-256 `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
  Theorem 1.2, printed p. 185 (PDF p. 9), (4.6), printed p. 201
  (PDF p. 25), Proposition 4.8 and its proof, printed pp. 201–203
  (PDF pp. 25–27), and (4.12), printed p. 204 (PDF p. 28).
- Henniart (2001), `henniart-2001-langlands-locale-gln-jtnb`,
  SHA-256 `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
  §§5.5–5.12, printed pp. 178–182 (PDF pp. 13–17).
- Arthur–Clozel (1989), `arthur-clozel-1989-base-change`,
  SHA-256 `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  Chapter I, Theorem 6.2(a), printed p. 51 (PDF p. 65); Chapter III,
  Theorem 4.2(d)–(e), printed p. 202 (PDF p. 216), Theorem 5.1, printed
  pp. 212–213 (PDF pp. 226–227), and §§6.2–6.4, printed pp. 215–217
  (PDF pp. 229–231).
