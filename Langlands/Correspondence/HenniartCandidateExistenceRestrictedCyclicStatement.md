# Henniart candidate existence from restricted cyclic transfer and geometry

`Langlands.Henniart.CandidateExistenceRestrictedCyclicStatement` gives the
finite-quotient candidate of Henniart (2000), Theorem 3.1 and §§3.7–3.8, under
six global inputs. It combines the restricted cyclic form of the spaced
exact-stabilizer reduction of Harris's Proposition 4.8 with the single-field
candidate construction.

## Global inputs

1. `Harris1998Theorem12CuspidalMultiplicityStatement` assumes a cuspidal
   class of rank \(n\geq 2\) over \(F=F^+I\), where \(F^+\) is totally real
   of even degree and \(I\) is imaginary quadratic. The class is conjugate
   self-dual with regular algebraic highest weight. The weights at each
   complex embedding are at distance at least two. The class has a
   supercuspidal component at a finite place whose residue characteristic
   splits in \(I\).
   For each prime \(\ell\) and supplied coefficient comparison, there is a
   semisimple \(\ell\)-adic Galois representation of rank \(an\) with
   \(a\geq1\). Its unramified comparison uses geometric Frobenius and the
   identity \(L(R_v,s)=L(\pi_v,s+(n-1)/2)^a\) at almost all finite places.
   [Theorem 1.2 with multiplicity](../Galois/Harris1998MultiplicityStatement.md)
2. `RestrictedCyclicRegularInductionStatement` gives a cuspidal weak
   induction for the regular orbit in a prime-degree cyclic extension
   of a CM field. The class over the extension has unitary central
   character and is weakly induced from a unitary Hecke character.
   It has supercuspidal components at the two unique places over a
   conjugate auxiliary pair. Every nonidentity Galois conjugate has a
   supercuspidal component at the distinguished place inequivalent to
   the original component, and the class is stable under no such
   element.
   [Restricted regular induction](../Automorphic/Unramified/RestrictedCyclicRegularInductionStatement.md)
3. `RestrictedCyclicStableDescentStatement` gives a cuspidal weak descent
   of the same rank for the Galois-stable class with unitary central
   character in the singleton branch. The class has supercuspidal
   components at the two unique places above the conjugate auxiliary
   pair in the prime-degree cyclic extension of CM fields.
   [Restricted stable descent](../Automorphic/Unramified/RestrictedCyclicStableDescentStatement.md)
4. `RestrictedCyclicWeakBaseChangeSupercuspidalStatement` descends
   supercuspidality from a cuspidal weak lift with supercuspidal components
   at two places, each unique above its place of the base. The base
   class has unitary central character. The cyclic extension is of
   prime degree and is unramified at infinity.
   [Supercuspidal descent](../Automorphic/Unramified/RestrictedCyclicWeakBaseChangeSupercuspidalStatement.md)
5. `RestrictedTowerBaseChangeHeckeComponentStatement` compares two
   unitary weak base-change chains along a prime cyclic tower. Every
   constituent at every level is supercuspidal at the places above the
   selected bottom place. There is a unique place of the terminal field
   above it, and the multisets of local components of the two terminal
   unitary Hecke families differ at that place. The conclusion is that
   the two compared supercuspidal components at the bottom place are
   inequivalent.
   [Restricted tower comparison](../Automorphic/Unramified/RestrictedTowerBaseChangeHeckeComponentStatement.md)
6. `RestrictedCyclicWeakBaseChangeComplexPlaceStatement` gives transport
   of the supplied complex-place parameters for weak base change and weak
   cyclic induction of the cuspidal classes with the auxiliary
   supercuspidal pair. Weak base change gives a biconditional for
   transported parameters. The induction clause gives the Langlands sum
   of the supplied parameters at all places over the selected complex place.
   [Restricted complex-place comparison](../Automorphic/Unramified/RestrictedCyclicWeakBaseChangeComplexPlaceStatement.md)

The geometric premise follows the multiplicity formulation in Henniart
(2001), §5.5, with the CM construction and regular highest-weight
conditions of the spaced route. The cyclic inputs use the restrictions
read off from the branches of Harris (1998), Proposition 4.8, including
the exact stabilizer in (4.12), and the singleton descent in Henniart
(2001), §§5.9–5.12. Regular induction and stable descent are restrictions
of Arthur–Clozel III.4.2(e) and III.4.2(d), with III.6.2–III.6.4.
The three local consequences use the strong lifting comparison of
III.5.1 in the Harris argument. At a complex place all extensions of
completions are split. The complex-place induction clause reads the sum of
the transported parameters through the weak base-change relation of the
induction orbit. The restricted cyclic reduction uses solutions of smaller
problems to supply the weak lifts in the distinctness argument. The theorem
`cyclicWeakInductionSupercuspidal` separately supplies the distinguished
supercuspidal component of the weak induction once it exists.
[Harris reduction with restricted cyclic inputs](../Global/Arithmetic/HarrisProposition48RestrictedCyclicReductionStatement.md)

## Candidate and source correspondence

For each homomorphism \(q\) from a \(p\)-adic field's absolute Galois group
to a finite group, `CandidateExistenceStatement` gives an integral linear
equivalence between submodules of the unitary Weil and supercuspidal
lattices. The Weil domain contains the full finite-factoring submodule for
\(q\). The equivalence satisfies `LatticeMap.HenniartProperties`, including
the isometry and degree and basis comparisons, rank-one and determinant
normalization by geometric reciprocity, compatibility with duals and the
specified twists, and equality
of the pair \(L\)- and \(\varepsilon\)-factors under the stated local
normalizations. The factor laws use nontrivial local additive characters,
self-dual measures and valid local-constant systems. The number fields use
universe `0`. The local field, Weil carriers, local supercuspidal carriers,
local-constant assignments and finite target group have independent
universe parameters. The global presentation and geometric representation
carriers share a sixth parameter, `uP`. The single-field construction first
produces the candidate at local supercuspidal carrier universe `0`.
Transport of the supercuspidal lattice gives the arbitrary carrier universe.
[Carrier transport](HenniartCandidateCarrierTransport.md)

The single-field construction globalizes all Brauer generators over one
CM base of even real degree. The full auxiliary character condition
(4.12) follows from Henniart's valuation-ring unit condition by norm
invariance. The construction doubles the initial regular weights and
globalizes them with the same positive integer scaling at every embedding.
The finite-order prescription leaves this infinity type unchanged. The
inducing character is \(\xi=X\psi\), where \(X\) has the scaled type. In
odd relative degree \(\psi=1\). In even relative degree the first norm
twist gives \(\psi\) the type `halfWeights`. The restrictions of the
components of \(\psi\) to each base completion coincide, so the gap
between the scaled weights is preserved. Henniart's Theorem 2.4 gives
normalized induction from unitarizable supercuspidals. Its corollary and
Lemma 2.8 supply the certified pole comparisons used for the isometry of
the generated lattices. Section 3.8 supplies the compatibility laws after
completing at the prescribed place.

The induction input is the totally complex specialization of
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedSupercuspidalInduction`.
The other two inputs are
`Langlands.Global.PoleComparison.relativeCertifiedPoleComparisonsTC` and
`Langlands.Global.PoleComparison.henniartCompositeMapTC`. The certified
comparisons apply Corollary 2.3 to witnessed pairs whose unitary
supercuspidal support gives temperedness.
[Supercuspidal induction](../Automorphic/AssociatedSupercuspidalInductionProof.md),
[certified pole comparisons](../Global/Factors/RelativeCertifiedPoleComparisonsTCProof.md),
[composite map](../Global/Factors/HenniartCompositeMapTCProof.md),
[Single-field construction and normalizations](HenniartCandidateExistenceExactStabilizerSpacedTCReductionStatement.md)

## Registered sources

- Henniart (2000), `henniart-2000-simple-proof`,
  SHA-256 `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
  Theorem 2.4 and its corollary, printed p. 445 (PDF p. 7), §2.8, printed
  pp. 447–448 (PDF pp. 9–10), and Theorem 3.1 with §§3.3–3.8, printed
  pp. 448–451 (PDF pp. 10–13).
- Harris (1998), `harris-1998-local-langlands`,
  SHA-256 `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
  Theorem 1.2, printed p. 185 (PDF p. 9), Proposition 4.8 and its proof,
  printed pp. 201–203 (PDF pp. 25–27), and (4.12), printed p. 204
  (PDF p. 28).
- Henniart (2001), `henniart-2001-langlands-locale-gln-jtnb`,
  SHA-256 `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
  §§5.1 and 5.5–5.12, printed pp. 177 and 178–182 (PDF pp. 12 and 13–17).
- Arthur–Clozel (1989), `arthur-clozel-1989-base-change`,
  SHA-256 `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  Chapter III, Theorem 4.2(d)–(e), printed p. 202 (PDF p. 216),
  Theorem 5.1, printed pp. 212–213 (PDF pp. 226–227), and §§6.2–6.4,
  printed pp. 215–217 (PDF pp. 229–231).
