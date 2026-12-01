# Global inputs for finite-image cyclic base-change compatibility, spaced Proposition 4.8 data

The module
`Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeSpacedReductionStatement`
defines one proposition,
`Langlands.Henniart.CandidateFiniteImageBaseChangeSpacedReductionStatement.{uK, uW, uV, uP}`,
and proves nothing. The proposition is the implication from seven named global inputs to
`Langlands.Henniart.CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV}`
(module `Langlands.Correspondence.HenniartCandidateBaseChangeFiniteImageReductionStatement`).

The inputs are the seven hypotheses of
`Langlands.Henniart.CertifiedCandidatePairGlobalizationTCStatement` (module
`Langlands.Correspondence.HenniartCandidatePairGlobalizationTCStatement`), but the first
and the seventh are restricted to data satisfying
`Langlands.Global.Harris.IsProposition48ExactStabilizerSpacedDatum`. Harris (1998),
Proposition 4.8, is assumed in its exact-stabilizer form only for data whose base field
has even real degree and whose inducing character has weights at distance at least two.
The monomial cyclic transfer is assumed only for Hecke characters that carry such a
datum.

## The conclusion

`CandidateFiniteImageBaseChangeCompatibilityReductionStatement` assumes
`CandidateExistenceStatement`. It asserts
`IsCandidateBaseChangeCompatibleOnFiniteImage S Ch` for every cyclic step `S`
of prime degree of p-adic fields, from the base field `S.base` to the top field
`S.top`, and every weak cyclic base change `Ch` of `S` that σ-lifts certify on
supercuspidal classes for every `σ ≠ 1`.

That predicate concerns an irreducible Weil class `σ` over `S.base` of
dimension `k + 1` and a decomposition `m` of its restriction to the Weil group of
`S.top` into irreducible classes. The class `σ` is represented by a unitary class
that factors through a finite quotient of the absolute Galois group of `S.base`.
The predicate also takes two rank hypotheses. Both are instances of
`StableMap.StableExistsAt` (module
`Langlands.Correspondence.HenniartStableMapStatement`), which says that every unitary
irreducible class of the given dimension that factors through a finite quotient
has a stable image:

- `hL : StableExistsAt S.base k.succPNat`, over the base field in the
  dimension of `σ`;
- `hm`, giving `StableExistsAt S.top` in the dimension of every member of `m`.

From these, `Extension.rankExtension` is Henniart's extension of the stable
images in one rank (Henniart (2000), §4.4). The predicate then asserts

```text
Ch k (Extension.rankExtension S.base hL σ) =
  m.pmap (fun τ h => ⟨τ.1, Extension.rankExtension S.top h τ.2⟩) hm
```

This equation compares supercuspidal classes with their ranks and
multiplicities. Thus `Ch` sends the image of `σ` to the multiset of the images
of the restriction constituents.

## The inputs

In this order:

1. `Langlands.Global.Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP}`
   (module `Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement`):
   Harris (1998), Proposition 4.8, for data satisfying
   `Harris.IsProposition48ExactStabilizerSpacedDatum`. This datum is the conjunction of
   the exact-stabilizer datum `Harris.IsProposition48ExactStabilizerDatum`, of
   `Harris.HasEvenRealDegree` for the base field (its maximal totally real subfield
   has even degree over `ℚ`) and of `Harris.IsRelativelySpaced` for the inducing
   character. The last clause says that at two distinct archimedean places of the
   CM field of the character above the same archimedean place of the base field, the
   components of the character differ by more than a power `(z/z̄)^k` with `|k| ≤ 1`
   (`Harris.rotation`). For components `(z/z̄)^{p}` and `(z/z̄)^{p'}` this says
   `|p − p'| ≥ 2`: the weights are at distance at least two.
2. `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP}`
   (module `Langlands.Automorphic.AssociatedFactorTCStatement`):
   Henniart (2000), Théorème 2.4, totally complex base.
3. `Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP}`
   (module `Langlands.Global.Factors.PoleComparisonTCStatement`):
   Henniart (2000), Corollaire 2.4 and Lemme 2.8, totally complex base.
4. `Langlands.Global.PoleComparison.HenniartCompositeMapTCStatement.{0, uK, uW, uP, uW}`
   (module `Langlands.Global.Factors.PoleComparisonTCStatement`):
   Henniart (2000), 3.8, totally complex base.
5. `Langlands.BaseChange.SigmaLiftUniquenessStatement.{uK, uK, uV, max uK uV, max uK uV}`
   (module `Langlands.BaseChange.SigmaLiftUniquenessStatement`):
   Henniart–Lemaire (2011), II.2.9, Remarque (2).
6. `Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP}`
   (module `Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement`):
   Arthur–Clozel (1989), Chapter III, Theorem 5.1, in support form.
7. `Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerStatement.{uK, uW, uP}`
   (module `Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerStatement`):
   the monomial cyclic transfer for a relatively regular conjugate-inverse Hecke
   character `ξ` of a CM field `D` inside the Galois field `L`, under the additional
   hypothesis that a number field `Lg` between `D` and `L`, a p-adic field `K` and
   local data are given for which `(F, D, Lg, ξ)` satisfies
   `Harris.IsProposition48ExactStabilizerSpacedDatum`. In particular `Lg` is the
   normal closure of `D/F`. Its Markdown traces it to the proof of Harris (1998),
   Proposition 4.8, to Henniart (2000), §§2.2 and 3.4, and to Arthur–Clozel (1989),
   Chapter III, Theorem 4.2. It is formulated for the globalization in Henniart's
   construction and is not a statement of these papers.

## Comparison with the globalization statement

Inputs 2–6 are hypotheses 2–6 of
`Langlands.Henniart.CertifiedCandidatePairGlobalizationTCStatement`, at the
same universe levels. That module's Markdown describes each of them.

- Its first hypothesis is `Harris.Proposition48ExactStabilizerStatement.{uK, 0, 0, 0, uP}`,
  for all data satisfying `Harris.IsProposition48ExactStabilizerDatum`. Input 1 is the
  same statement restricted to data that also have the two spacing clauses. The
  theorem
  `Harris.proposition48ExactStabilizerSpacedStatement_of_proposition48SpacedStatement`
  (module `Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement`)
  derives input 1 from the spaced general-position form
  `Harris.Proposition48SpacedStatement`.
- Its seventh hypothesis, `Langlands.Global.HenniartMonomialCyclicTransferStatement.{uW, uP}`,
  asks for the transfer for every relatively regular conjugate-inverse Hecke
  character, with no datum. Input 7 is its restriction to characters with the
  spaced exact-stabilizer datum. It has the additional universe `uK` of the local
  field of the datum.

Since each restricted input follows from the corresponding unrestricted hypothesis,
the proposition here implies the version with the unrestricted first and seventh
inputs. This module does not prove that.

## Why the spaced data suffice

Henniart (2001), §5.5, states the theorem of Clozel and Kottwitz in the form with
multiplicity, and §§5.7–5.11 use it to carry out the arguments of Harris (1998), §4, and
Henniart (2000), §3. Henniart's hypothesis (ii) asks only that the representation be
algebraic at infinity and regular. By the Remarque after the theorem, regularity means
that the infinitesimal character is regular. The Library states that theorem as
`Langlands.GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement`
(module `Langlands.Galois.Harris1998MultiplicityStatement`), with hypotheses added to
Henniart's. Two of them are even degree over `ℚ` of the totally real subfield of the
CM base field, and regular highest weight
(`CuspidalOperatorRealization.IsoClass.HasRegularHighestWeight`, module
`Langlands.Automorphic.RegularHighestWeight`: the weights at each complex embedding are
at distance at least two from one another). The reductions of Proposition 4.8 in the
module `Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement` take that
statement as input. They therefore conclude only the spaced forms
`Harris.Proposition48SpacedStatement` and
`Harris.Proposition48ExactStabilizerSpacedStatement`, whose data carry the two spacing
clauses. Inputs 1 and 7 are restricted to such data. The two clauses have different
origins.

- **Even real degree** comes from Henniart's construction. In Henniart (2001), §5.1,
  the fields of the construction contain a real quadratic field `R`: the base field
  is `F = F⁺IR`, with `F⁺` totally real and `I` imaginary quadratic. Henniart (2000),
  §3.3, likewise adjoins a real quadratic field to the totally real fields. The
  maximal totally real subfield of such a CM field contains a real quadratic field,
  so its degree over `ℚ` is even. The theorem `Harris.HasEvenRealDegree.of_algebra`
  (module `Langlands.Global.Arithmetic.HarrisProposition48SpacedData`) passes even
  real degree from a CM field to a CM extension of it.
- **Weights at distance at least two** are not taken from the sources. Henniart asks
  only for distinct weights. The characters of Henniart (2000), §3.4, condition 2),
  have archimedean components `(z/z̄)^{p_v}` with distinct integers `p_v`. Henniart
  (2001), §5.7, condition (ii), imposes the same on the characters used in §§5.7–5.11.
  The printed Proposition 4.8 asks only for relative regularity. The gap of at least
  two is the Library's choice of infinity type for regular highest weight. The
  inducing characters are taken with exponents at distance at least two, so that the
  theorem with multiplicity applies in the form
  `Harris1998Theorem12CuspidalMultiplicityStatement`. Proposition 4.8 then follows in
  the form `Harris.Proposition48ExactStabilizerSpacedStatement`. The construction
  allows this choice. In Henniart (2000), §3.6, the proof of Lemme 3 takes the
  integers `q_v` subject only to being distinct. Lemme 1 of §3.5 gives the exponents
  `m q_v` with `m > 0`, and the finite-order character of Lemme 2 is trivial at the
  complex places. Integers `q_v` at distance at least two therefore give exponents at
  distance at least two.

The theorem `Langlands.Global.henniartHarrisDatumSpaced` (module
`Langlands.Global.Arithmetic.HenniartHarrisDatumSpacedProof`) proves that Henniart's
realization admits a datum with both spacing properties in the general-position form
`Harris.IsProposition48SpacedDatum`.

In the relative construction, the transfer is applied to the characters for which
Proposition 4.8 provides a cuspidal representation, so each comes with its datum. Its CM
field `D` lies in the Galois field `L` of the construction. Since `L` is Galois over the
base, it contains the normal closure of `D` over the base. This matches Henniart (2000),
§3.4, where the Galois closure of the field of the character is taken inside the fixed
Galois extension. Thus the transfer is needed only in the form of input 7. This module
proves none of these facts about the construction.

## Origin

The implication is not a statement of the literature. It has two steps.

- The global step gives, for each pair of finite quotients, a pair of candidates
  compatible with `Ch`. This is the relative version, for the two ends of a cyclic
  step at once, of the construction of candidates in Henniart (2000), §§3.3–3.8 and
  4.1. For the unrestricted inputs it is
  `CertifiedCandidatePairGlobalizationTCStatement`, whose conclusion is
  `CertifiedCandidatePairCompatibilityStatement` (module
  `Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement`).
- The local step evaluates on such a pair the stable images of Henniart (2000),
  §§4.1–4.4. It is `CandidatePairFiniteImageReductionStatement` (same module), which
  the Library proves as `candidatePairFiniteImageReduction` (module
  `Langlands.Correspondence.HenniartCandidatePairFiniteImageReductionProof`).

A stable image is not the common value of all candidates. Henniart's
Théorème 4.2(a) asserts independence of the choices only for extensions that
contain a bound depending on the class. Correspondingly,
`StableMap.IsStableImage` requires a finite quotient through which the class
factors, at which candidates exist and all send the class to the same value. The
lemma `StableMap.IsStableImage.exists_quotient` (module
`Langlands.Correspondence.HenniartStableImage`) extends this to every candidate
at a finite quotient refining that witnessing quotient. The local step applies
the compatible pair at two quotients: over the base field, the witnessing
quotient for the stable image of `σ`; over the top field, a common refinement
of the witnessing quotients for the members of `m`.

## Universes

`uK` is the universe of the local fields, `uW` that of the Weil representation
carriers, `uV` that of the local automorphic carriers, and `uP` that of the
global presentations. They are independent, and `uP` does not occur in the
conclusion. The number fields of the inputs are in universe `0`. In input 1 the
level parameters of `Harris.Proposition48ExactStabilizerSpacedStatement` are, in
order, those of the local field, of the three number fields of the datum and of the
global presentations.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), 177–210: Proposition 4.8, printed p. 201, its
  proof and the Remark in it, printed pp. 201–203, in §4, printed pp. 198–206. Registered
  `harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
  un corps p-adique*, Invent. Math. 139 (2000), 439–455: §2.2, printed p. 444;
  Théorème 2.4 and its Corollaire, printed p. 445; Lemme 2.8, printed pp. 447–448;
  §§3.3–3.8, printed pp. 449–451; §§4.1–4.4, printed pp. 452–453. Registered
  `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor.
  Nombres Bordeaux 13 (2001), 167–187: §5.1, printed p. 177; §5.5 with its Remarque,
  printed pp. 178–179; §§5.7–5.11, printed pp. 179–182, with condition (ii) of §5.7
  on p. 180. Registered `henniart-2001-langlands-locale-gln-jtnb`, SHA-256
  `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour
  GL_n en caractéristique non nulle*, Mém. SMF 124 (2011): II.2.9, Proposition and
  Remarque (2), printed pp. 69–70. Registered
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
  Theory of the Trace Formula*, Annals of Mathematics Studies 120 (1989):
  Chapter III, Theorem 4.2, printed pp. 202–203, and Theorem 5.1, printed
  pp. 212–213. Registered `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
