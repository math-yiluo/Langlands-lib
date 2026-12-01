# Strong multiplicity one for isobaric automorphic representations of `GL_n`: proof

`Langlands.Global.isobaricStrongMultiplicityOne` proves
`Langlands.Global.IsobaricStrongMultiplicityOneStatement.{u, uQ}` unchanged, with
all of its hypotheses and both universe parameters: `u` for the number field and
every local carrier, and `uQ` for the factor universe of the spectral
presentations inside `IsIsobaric`.

[Target statement](IsobaricStrongMultiplicityOneStatement.md)

The statement is Getz–Hahn (2024), Corollary 11.7.3. Let `F` be a number field
with `[CompactSpace (AdeleQuotient F)]`, `r : ℕ`, and let `Q`, `Q'` be
irreducible automorphic operator subquotients of `GL_(r+1)` over `F` that are
isobaric (`IrreducibleOperatorSubquotient.IsIsobaric.{u, uQ}`). Let `S` be a
finite set of finite places. Suppose that for every finite place `v ∉ S` some
`A : AutomorphicObject.{u, u} (padicField v) r.succPNat`, an irreducible
admissible smooth representation of `GL_(r+1)(F_v)`, has injective intertwining
maps into `Q.subquotient.localRepresentation v` and into
`Q'.subquotient.localRepresentation v`. Then `Nonempty (Q.Equivalence Q')`: a
linear equivalence of the quotient carriers intertwines the finite adelic
translations, the compact actions and the enveloping-algebra actions.

## Proof

The Lean proof is one application:

```lean
isobaricStrongMultiplicityOne_of_rigidity_and_real_parameters.{u, uQ}
  cuspidalInducingDataRigidity.{u, uQ}
  Langlands.Archimedean.realStandardIsotypicParameterUniqueness.{u, u}
```

It combines three results of the Library.

1. `Langlands.Global.isobaricStrongMultiplicityOne_of_rigidity_and_real_parameters`
   (`Langlands/Global/Factors/IsobaricStrongMultiplicityOneReduction.lean`)
   proves `IsobaricStrongMultiplicityOneReductionStatement.{u, uQ}`, the
   implication
   `CuspidalInducingDataRigidityStatement.{u, uQ} →
   Archimedean.RealStandardIsotypicParameterUniquenessStatement.{u, u} →
   IsobaricStrongMultiplicityOneStatement.{u, uQ}`.
   It unpacks the two isobaric witnesses into families of cuspidal realizations
   with spectral presentations. `exists_cuspidalMatching_of_common_finitePlace_embeddings`
   applies the rigidity premise outside `S` and the exceptional sets of the
   presentations, and gives a bijection of the two families with equal
   positive-rank cuspidal classes. At every finite place,
   `IrreducibleOperatorSubquotient.exists_common_finitePlace_isotypic_of_isobaricSum`
   turns the matched classes into one irreducible admissible type for which both
   restrictions are isotypic. At every real place the real-parameter premise,
   through `perm_expanded_pooled_parameters_of_matched_classes` and
   `IrreducibleOperatorSubquotient.common_realPlaceIsotypic_of_moeglin_perm`,
   gives a common irreducible admissible `(𝔤, K)`-type. At every complex place
   `IrreducibleOperatorSubquotient.common_complexPlaceIsotypic_of_perm` does the
   same. `nonempty_equivalence_of_common_admissible_localComponents` then gives
   the operator equivalence. The page
   [IsobaricStrongMultiplicityOneReduction](IsobaricStrongMultiplicityOneReduction.md)
   describes each step with its sources.
2. `Langlands.Global.cuspidalInducingDataRigidity`
   (`Langlands/Global/Factors/CuspidalInducingDataRigidityProof.lean`) proves
   `CuspidalInducingDataRigidityStatement.{u, uQ}` for all universes
   (Jacquet–Shalika 1981 II, Theorem (4.4); Getz–Hahn, Theorem 10.7.2).
   [Rigidity proof](CuspidalInducingDataRigidityProof.md)
3. `Langlands.Archimedean.realStandardIsotypicParameterUniqueness`
   (`Langlands/Representation/Archimedean/RealStandardIsotypicParameterUniquenessProof.lean`)
   proves `RealStandardIsotypicParameterUniquenessStatement.{uV, uW}` for all
   universes: two real standard modules of the same rank that embed in a module
   isotypic of one irreducible admissible type have the same multiset of Mœglin
   data.
   [Real parameter uniqueness proof](../../Representation/Archimedean/RealStandardIsotypicParameterUniquenessProof.md)

The proof instantiates the rigidity at the target's universes `u` and `uQ` and
the real parameter uniqueness at `uV := u` and `uW := u`. The two premises of the
reduction are then exactly these results, and its conclusion is the target.

## Route and provenance

Getz–Hahn leave Corollary 11.7.3 as Exercise 11.8 and give no proof. The paired
Markdown of the target, §5, proposes a route through admissibility and the
restricted-tensor factorization of irreducible automorphic representations
(Borel–Jacquet 1979, Flath 1979), the rigidity of cuspidal inducing data, and the
uniqueness of local Langlands quotients at each place. The implemented proof
follows that route in its last three steps (same cuspidal data, same local
components at every place, conclusion from common local components), as carried
out by the reduction. It does not prove the general admissibility and
archimedean factorization of its first step. Instead the reduction obtains, at
each place, one irreducible admissible type for which the restrictions of both
`Q` and `Q'` are isotypic, and
`nonempty_equivalence_of_common_admissible_localComponents` builds the
equivalence from these types. That isotypy is the argument at the end of the
proof of Flath, Theorem 1, and the equivalence uses the cyclic form of his
uniqueness argument in Theorem 3.

- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*,
  Graduate Texts in Mathematics 300, Springer (2024), registered source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`:
  Corollary 11.7.3, printed p. 309 (PDF p. 320), the statement proved;
  Theorems 10.6.3 and 10.6.4, printed pp. 285–286 (PDF pp. 297–298), the local
  spherical facts used by the reduction at the finite places; Theorem 10.7.2,
  printed p. 287 (PDF p. 299), the rigidity premise; Definition 10.7.6,
  printed p. 288 (PDF p. 300), isobaric representations.
- H. Jacquet and J. Shalika, *On Euler Products and the Classification of
  Automorphic Forms II*, Amer. J. Math. **103** (1981), 777–815, registered
  source `jacquet-shalika-1981-euler-ii`: Theorem (4.4), printed p. 809, the
  source of the rigidity.
- D. Flath, *Decomposition of representations into tensor products*, Proc.
  Sympos. Pure Math. 33, Part 1 (1979), registered source
  `flath-1979-tensor-products` (Corvallis Part I file, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`): the
  isotypy of the restriction at the end of the proof of Theorem 1, printed
  p. 180 (PDF p. 176); Theorem 3, printed p. 181 (PDF p. 177).
- A. Knapp, *Local Langlands correspondence: the archimedean case* (1994),
  registered source `knapp-1994-archimedean-llc`, SHA-256
  `0e1f9bc9986fc136081f0eed1aaafb50302acacb5a23e9538581f2f5b533198b`:
  Theorem 1(c), printed p. 400 (PDF p. 410), and Theorem 4, printed p. 405
  (PDF p. 415), the real and complex Langlands classification on which the
  reduction's comparison at the real and complex places rests.

## Checks

The module compiles with no errors and no warnings. The theorem has universe
parameters `u` and `uQ`. It depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
