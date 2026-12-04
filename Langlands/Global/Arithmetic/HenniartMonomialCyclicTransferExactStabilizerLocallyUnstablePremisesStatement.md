# Spaced monomial cyclic transfer with the auxiliary twist condition from named inputs

`Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerLocallyUnstablePremisesStatement.{uK, uW, uP}`
is a curried implication. The conclusion
`HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement` attaches
cuspidal classes of a unitary isobaric weak base change to the constituents of a
restricted induced reciprocity representation. Its auxiliary hypothesis gives
field containment or absence of a local supercuspidal self-twist at the auxiliary
place for each Hecke character with norm kernel for the cyclic extension.

The universes `uK`, `uW` and `uP` respectively belong to the `p`-adic field of
the Harris datum, the carriers of the relative Weil representations and the
automorphic spectral presentations. They are independent. The number fields
have universe zero, and both spectral-presentation universes in the cyclic
premises take the value `uP`. The multiplicity premise uses `uP` for both
the Galois representation space and the spectral presentation.
[Spaced monomial transfer with the auxiliary twist condition](HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.md)

## Premises in Lean order

1. `Langlands.GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement`
   is the Clozel–Kottwitz Galois attachment with multiplicity, as stated in
   Henniart 2001, §5.5, printed pp. 178–179. The Library's form applies to
   a conjugate self-dual cusp of matrix rank \(n\ge 2\) over a CM field
   presented as the compositum of a totally real field of even degree and
   an imaginary quadratic field. It takes a regular highest weight at
   infinity, with weights spaced by at least two, and a supercuspidal
   component at a place of residue characteristic split in that imaginary
   quadratic field. For every prime \(\ell\) and field isomorphism
   \(\mathbb C \simeq \overline{\mathbb Q}_\ell\) it gives a continuous
   semisimple representation of dimension \(an\) for some \(a\ge 1\).
   At all but finitely many finite places it is unramified and its Euler
   factor is the \(a\)-th power of the automorphic factor with the shift
   \((n-1)/2\). The attachment rests on the cohomology of unitary Shimura
   varieties.
   [Theorem 1.2 with multiplicity](../../Galois/Harris1998MultiplicityStatement.md)
2. `RestrictedCyclicRegularInductionStatement` is the existence clause of
   regular cyclic automorphic induction in prime degree. The base is CM.
   The cuspidal input over the upper field has unitary central character,
   is itself weakly induced from a unitary Hecke character, and has
   supercuspidal components at the unique places above a distinct pair of
   conjugate base places. Every nonidentity Galois element moves the input
   class and admits a conjugate with a supercuspidal component at the first
   place in a different smooth class. The conclusion is a cuspidal weak
   induction to the base. This form uses the existence part of
   Arthur–Clozel III.6.2, printed pp. 215–217, Lemma III.6.4, printed pp. 217–218,
   and III.4.2(e), printed p. 202, in prime degree.
   [Restricted regular induction](../../Automorphic/Unramified/RestrictedCyclicRegularInductionStatement.md)
3. `RestrictedCyclicStableDescentStatement` gives a cuspidal descent of the
   same rank in prime degree over CM fields. The upper cuspidal realization
   has unitary central character, is Galois stable, and is supercuspidal
   above the distinct conjugate pair with unique places above each. The
   upper class is a weak base change of the descent. This is the existence
   part of Arthur–Clozel III.4.2(d), printed p. 202, and III.6.3, printed
   p. 217, in the form for the Harris singleton step.
   [Restricted stable descent](../../Automorphic/Unramified/RestrictedCyclicStableDescentStatement.md)
4. `RestrictedCyclicWeakBaseChangeSupercuspidalStatement` descends
   supercuspidality to a downstairs cuspidal class with unitary central
   character. The prime cyclic extension is unramified at infinity.
   Two distinct finite places have unique places above them, where the
   same spectral presentation of the cuspidal weak base change has
   supercuspidal components. The conclusion concerns the first finite
   place downstairs. The local base-change comparison uses Arthur–Clozel
   I.2 and I.6.2(b), printed pp. 14–19 and 51. The fibre of weak base change
   comes from III.3.1, printed p. 201. The second supercuspidal place
   provides the twisted cuspidal test in the simple trace formula route.
   Henniart–Lemaire II.6.3–6.6, printed pp. 119–123, gives the comparison
   of the simple and twisted trace formulas in the function-field setting.
   The unramified comparison in II.6.11, printed p. 127, is used for
   the corresponding fibre description in II.6.12, printed pp. 128–129.
   [Restricted supercuspidal descent](../../Automorphic/Unramified/RestrictedCyclicWeakBaseChangeSupercuspidalStatement.md)
5. `RestrictedTowerBaseChangeHeckeComponentStatement` compares components
   through two chains of successive unitary weak base changes in a prime
   cyclic tower. Every constituent at every level has a supercuspidal
   component at every place above the chosen base place, and the top
   field has a unique place above it. The chains start at equal-rank cuspidal
   realizations with unitary central characters and end at unitary Hecke
   families whose local components at the top place cannot be matched
   by any permutation.
   The conclusion compares any two spectral presentations of the starting
   realizations with supercuspidal components at the base place, and gives
   distinct smooth classes there. For each supplied step the mathematical
   basis is strong lifting for representations induced from unitary cuspidal
   data, Arthur–Clozel III.4.1 and III.5.1, printed pp. 202 and 212–213,
   and local uniqueness for the tempered data, I.6.2(a), printed p. 51.
   [Restricted tower comparison](../../Automorphic/Unramified/RestrictedTowerBaseChangeHeckeComponentStatement.md)
6. `RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement` gives a
   unitary singleton isobaric weak base change of a cuspidal weak induction
   of a unitary Hecke character. It applies to a prime cyclic extension
   of CM fields and a realization with unitary central character and
   supercuspidal components at a distinct conjugate pair. The class
   has no global determinant self-twist by the specified norm-kernel
   character. At least one of the conjugate places has two distinct places
   above it or lacks a supercuspidal component stable under the local twist.
   The result is the restricted existence clause of Arthur–Clozel
   III.4.2(a), printed p. 202, with proof on pp. 203–206. Henniart–Lemaire
   II.4.12, printed p. 96, gives the shape of the supercuspidal lift at a
   non-split place.
   [Split-or-unstable lift](../../Automorphic/Unramified/RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.md)

The cyclic premises are in `Langlands.Automorphic.Unramified`.

## Mathematical origin

The one-place spaced reduction of Harris's Proposition 4.8 takes the first
five premises and restricted B7 alongside its structural inputs.
The theorem `Harris.proposition48RestrictedCyclicSingletonBranch` supplies
the singleton step, using the restricted descent inputs, the Galois
attachment with multiplicity and restricted B7.
[Singleton branch proof](HarrisProposition48RestrictedCyclicSingletonBranchProof.md)

The theorem `restrictedCyclicBaseChangeComplexPlaceCompatibility` proves
the restricted complex-place comparison, which gives both clauses of
restricted B7 via
`restrictedCyclicWeakBaseChangeComplexPlaceReduction`.
[Complex-place compatibility proof](../../Automorphic/Unramified/RestrictedCyclicBaseChangeComplexPlaceCompatibilityProof.md)
[Restricted B7 reduction](../../Automorphic/Unramified/RestrictedCyclicWeakBaseChangeComplexPlaceReductionProof.md)

Mackey recursion supplies the chains used by the distinctness argument.
The one-place result gives the constituent classes in the contained Mackey
case and the supercuspidality facts for the non-contained case. Absence of a local
supercuspidal self-twist there excludes a global determinant self-twist and
selects the lift in premise 6. Restricting the weak association to the
singleton lift gives the constituent over the cyclic field.
[One-place spaced reduction](HarrisProposition48RestrictedCyclicReductionStatement.md)

The registered sources cited above have the following retained file hashes.

| Source | SHA-256 |
|---|---|
| `harris-1998-local-langlands` | `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b` |
| `henniart-2001-langlands-locale-gln-jtnb` | `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5` |
| `arthur-clozel-1989-base-change` | `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19` |
| `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61` | `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0` |
