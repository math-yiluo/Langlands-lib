# Finite-image compatibility from two restricted global inputs

The module
`Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeRestrictedInputsReductionStatement`
defines one proposition,
`Langlands.Henniart.CandidateFiniteImageBaseChangeRestrictedInputsReductionStatement.{uK, uW, uV}`.
It is the implication from two named global inputs to
`Langlands.Henniart.CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV}`
(module `Langlands.Correspondence.HenniartCandidateBaseChangeFiniteImageReductionStatement`).
The module contains the definition only.

## The conclusion

`CandidateFiniteImageBaseChangeCompatibilityReductionStatement` assumes
`CandidateExistenceStatement`. It asserts `IsCandidateBaseChangeCompatibleOnFiniteImage S Ch`
for every cyclic step `S` of prime degree of p-adic fields and every weak cyclic base
change `Ch` of `S` that σ-lifts certify on supercuspidal classes for every `σ ≠ 1`.
For an irreducible Weil class of `S.base` that factors through a finite quotient of the
absolute Galois group, the predicate says that `Ch` sends Henniart's extension of its
stable image to the multiset of the extended stable images of its restriction
constituents over `S.top` (Henniart (2000), §4.4). The page of
[`CandidateFiniteImageBaseChangeSpacedReductionStatement`](HenniartCandidateFiniteImageBaseChangeSpacedReductionStatement.md)
states the predicate in full.

The universes of the conclusion are those of the local fields (`uK`), of the Weil
representation carriers (`uW`) and of the local automorphic carriers (`uV`); they are
independent.

## The inputs

In this order, both with all number fields and global presentations in universe `0`:

1. `Langlands.GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement.{0, 0, 0}`
   (module `Langlands.Galois.Harris1998MultiplicityStatement`): Harris (1998),
   Theorem 1.2, in the form with multiplicity of Henniart (2001), §5.5. For a cuspidal
   class `c` of `GL_n(𝔸_E)`, `n ≥ 2`, over a CM field `E = E₀ K₀` with `E₀` totally real
   of even degree over `ℚ` and `K₀` imaginary quadratic, with regular highest weight,
   conjugate self-dual and supercuspidal at a finite place whose residue characteristic
   splits in `K₀`: for every prime `ℓ` and every isomorphism `ℂ ≅ ℚ̄_ℓ` there are `a ≥ 1`
   and a semisimple `ℓ`-adic representation of `Gal(Ē/E)` of dimension `a n` with
   `L(R_v, s) = L(c_v, s + (n - 1)/2)^a` at almost every finite place `v`.
2. `Langlands.Automorphic.Unramified.RestrictedCyclicRegularInductionStatement.{0, 0, 0, 0}`
   (module `Langlands.Automorphic.Unramified.RestrictedCyclicRegularInductionStatement`):
   Arthur–Clozel (1989), Lemma III.6.4 with Theorem III.6.2 (and Theorem III.4.2(e) in
   prime degree), restricted as follows. Let `E/F` be Galois of prime degree with `F` a
   CM field, and let `v₀` be a finite place of `F` different from its complex conjugate
   `c(v₀)`, with unique places `w₀` and `wc` of `E` above `v₀` and `c(v₀)`. Let `T` be a
   cuspidal class over `E` with unitary central character that is a weak automorphic
   induction of a unitary Hecke character of some extension of `E`, is supercuspidal at
   `w₀` and at `wc`, is stable under no `σ ≠ 1`, and has for every `σ ≠ 1` a conjugate
   whose component at `w₀` is supercuspidal and not isomorphic to that of `T`. Then
   there is a cuspidal class `c` over `F` that is weakly automorphically induced from `T`
   (`IsoClass.IsWeakInductionOf c T.isoClass`); its rank is `[E : F]` times the rank of
   `T` (`IsoClass.IsWeakInductionOf.rank_eq`).

Lean form:

```lean
def CandidateFiniteImageBaseChangeRestrictedInputsReductionStatement : Prop :=
  GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement.{0, 0, 0} →
  Automorphic.Unramified.RestrictedCyclicRegularInductionStatement.{0, 0, 0, 0} →
  CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV}
```

## Origin

The implication is derived; it is not a statement of the cited papers. Henniart
(2000), §§3.3–3.8, constructs candidates for the local correspondence from global
monomial data; §§4.1–4.3 show that the candidate values are stable, that is,
independent of the auxiliary choices, and §4.4 extends them by unramified twists. The
global input of that construction is Harris (1998), Proposition 4.8. The comparison of
the candidates across a cyclic step of prime degree, which the conclusion asserts, is
not in these papers: it belongs to the derived reduction, which carries out the
construction relative to the cyclic step, with Proposition 4.8 in the spaced
exact-stabilizer form and the monomial cyclic transfer in the locally unstable form. The restricted cyclic reduction
of the spaced Proposition 4.8 (`Global.Harris.proposition48RestrictedCyclicReduction`)
and the premises form of the locally unstable transfer
(`Global.henniartMonomialCyclicTransferExactStabilizerLocallyUnstableOfPremises`) both take
Theorem 1.2 with multiplicity and restricted regular cyclic induction among their
inputs; these two are the inputs of the statement.

`CandidateFiniteImageBaseChangeLocallyUnstableSupportReductionStatement` states the
same conclusion from seven global inputs, among them the spaced exact-stabilizer form
of Proposition 4.8, the comparison of cyclic base change on unitary supports and the
locally unstable monomial cyclic transfer. The proposition here replaces those seven by
the two inputs above.

## References

- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field,
  `n < p`*, Invent. Math. 134 (1998), Theorem 1.2 and Section 4, Proposition 4.8,
  printed pp. 201–203.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour `GL(n)` sur un
  corps `p`-adique*, Invent. Math. 139 (2000), §§3.3–3.8 and 4.1–4.4.
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001), §5.5, printed p. 179.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
  the Trace Formula*, Annals of Math. Studies 120 (1989), Chapter III, Theorems 4.2,
  6.2 and Lemma 6.4.
