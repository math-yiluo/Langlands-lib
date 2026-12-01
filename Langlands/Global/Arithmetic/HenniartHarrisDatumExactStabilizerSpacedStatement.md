# Henniart's datum characters with exact Weil stabilizer and weights at distance at least two

Module `Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerSpacedStatement`,
namespace `Langlands.Global`. It imports
`HenniartHarrisDatumExactStabilizerStatement` and
`HarrisProposition48SpacedData`, which defines `Harris.IsRelativelySpaced`.

## The statement

`HarrisDatumCharacterRealizationExactStabilizerSpacedStatement.{uF, uE, uE', uL} : Prop`
says: for every prime `p`, `p`-adic field `F`, finite extension `F'/F`, CM
number fields `E`, `E'`, `L` (with the algebra maps `E → E'`, `E → L`,
`E' → L`), subfield `K₀ ⊆ E`, place data `P Ps : PlaceDatum F F' E E' L`, ring
isomorphisms `φ : E'_{P.v'} ≃ F'` and `φs : E'_{Ps.v'} ≃ F'`, and group
isomorphism `θ : Gal(L/E) ≃ Gal(F̃/F)` (with `F̃` the Galois closure of `F'/F`)
forming a paired-place configuration
(`IsPairedPlaceConfiguration K₀ P Ps φ φs θ`), for every reciprocity family
`e` with `NormalizedReciprocity F e`, and for every continuous character `χ₀`
of `F'^×`, there are characters `χ, χs` of `F'^×` and a Hecke character `ξ`
of `E'` such that

- `Harris.IsProposition48ExactStabilizerDatum e χ χs K₀ P Ps ξ`;
- `Harris.IsRelativelySpaced E ξ`: above every archimedean place `τ` of `E`,
  for distinct places `w ≠ w'` of `E'` above `τ` and every `k` with
  `|k| ≤ 1`, the archimedean components of `ξ` at `w` and `w'`, read on
  `E_τ^×`, are not related by the factor `rotation E τ ^ k`; for the algebraic
  conjugate-inverse characters of the datum this says that the weights at
  embeddings of `E'` over a common embedding of `E` are at distance at least
  two;
- `χ u = χ₀ u` for every unit `u` of the valuation ring of `F'` (discrete
  valuation `1`).

## The single change

The proposition is `HarrisDatumCharacterRealizationExactStabilizerStatement`
(module `HenniartHarrisDatumExactStabilizerStatement`) with the conjunct
`Harris.IsRelativelySpaced E ξ` inserted after the datum. Binders, instance
arguments, universe parameters `uF uE uE' uL` and hypotheses are the same, in
the same order. It stands to that proposition as
`Harris.HarrisDatumCharacterRealizationSpacedStatement` (module
`HenniartHarrisDatumSpacedProof`) stands to
`HarrisDatumCharacterRealizationStatement`.

The module proves that the new proposition implies the old one:

```
theorem harrisDatumCharacterRealizationExactStabilizerStatement_of_spaced
    (h : HarrisDatumCharacterRealizationExactStabilizerSpacedStatement.{uF, uE, uE', uL}) :
    HarrisDatumCharacterRealizationExactStabilizerStatement.{uF, uE, uE', uL}
```

It applies `h` to the same data and forgets the spacing conjunct.

## Provenance

The published statement is Henniart (2000), §3.6, Lemme 3 (printed p. 451),
read in the hypotheses of Harris (1998), Proposition 4.8 (printed p. 201),
with the auxiliary character subject to Harris's condition (4.12) (proof of
Lemma 4.7, printed p. 204) through condition 3) of Henniart (2000), §3.4
(printed p. 449); its Markdown gives the details.

The added conjunct is not in the printed sources. It is a choice of the
infinity type of `ξ`, made for the Library's form of the multiplicity
argument in which Proposition 4.8 is used. That argument comes from
Henniart (2001):

- §5.5 (printed pp. 178–179) states the theorem of Clozel and Kottwitz in the
  form with multiplicity, for cuspidal representations that are conjugate
  self-dual, algebraic and regular at infinity, and a discrete series at a
  finite place split in the imaginary quadratic field. By the Remark that
  follows it (printed p. 179), "regular" means that the infinitesimal
  character is regular. §§5.7–5.11 (printed pp. 179–182) carry out with it
  the argument of Harris (1998), §4, which includes Proposition 4.8. There
  the inducing character only needs distinct weights at the embeddings over
  each embedding of the base (§5.7(ii), printed pp. 179–180), so adjacent
  integers are allowed.
- §5.1 (printed p. 177): the fields of that argument all contain a real
  quadratic field, so their maximal totally real subfields have even degree
  over `ℚ`.

The Library states the multiplicity input as
`Langlands.GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement`,
over CM base fields of even real degree and for classes of regular highest
weight (the predicate `HasRegularHighestWeight` of module
`Langlands.Automorphic.RegularHighestWeight`, built on
`Langlands.Global.ArchimedeanGL.IsRegularHighestWeightCharacter`: an integral
highest weight strictly decreasing at every embedding). That is stronger than a regular
infinitesimal character: the infinitesimal parameters are the highest weight
shifted by `ρ`, which adds one to each adjacent gap, so a regular highest
weight means parameters at distance at least two. Proposition 4.8 with this
input is `Harris.Proposition48ExactStabilizerSpacedStatement` (module
`HarrisProposition48MultiplicityStatement`). Its hypothesis is
`Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ`: the
exact-stabilizer datum, `Harris.HasEvenRealDegree E` and
`Harris.IsRelativelySpaced E ξ`. The weights of the classes induced from `ξ`
are those of `ξ` up to a common shift, so they come from a regular highest
weight when the weights of `ξ` above each archimedean place of `E` are at
distance at least two. This is why the Library adds the spacing. The printed
Proposition 4.8 also allows more general archimedean types (Harris 1998,
Remark, printed p. 202). The new proposition supplies the datum together with
this spacing conjunct; the even real degree concerns the base field `E` alone
and is not part of this statement.

## Why the statement is expected to hold

The realization of the exact-stabilizer datum
(`harrisDatumCharacterRealizationExactStabilizer`, module
`HenniartHarrisDatumExactStabilizerProof`) builds `ξ = X * ψ`, where
`X` is a conjugate-inverse Hecke character with prescribed infinity type
`m · regularWeights` and prescribed unit components at the two places, and `ψ`
is a weight-one correction or `1`. The realization with weights at distance at
least two (`HarrisDatum.harrisDatumCharacterRealizationSpaced_of_halfWeight`,
module `HenniartHarrisDatumSpacedProof`) runs the same
construction with the infinity type `2 · regularWeights`: the doubled weights
stay anticyclotomic and distinct above each place of `E`, and the weights of
`ξ` differ by twice a non-zero integer. The two changes concern different
parts of the construction (the auxiliary unit prescription at `Ps`, and the
archimedean weights), so they can be combined. This module does not prove the
statement.

## Sources

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
  un corps p-adique*, Invent. Math. 139 (2000), §3.4, condition 3), printed
  p. 449, and §3.6, Lemme 3, printed p. 451. Registered source
  `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor.
  Nombres Bordeaux 13 (2001), §5.1 (printed p. 177), §5.5 (printed
  pp. 178–179) and §§5.7–5.11 (printed pp. 179–182). Registered source
  `henniart-2001-langlands-locale-gln-jtnb`, SHA-256
  `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), Proposition 4.8, printed p. 201, the
  Remark in its proof, printed p. 202, and condition (4.12) in the proof of
  Lemma 4.7, printed p. 204. Registered source
  `harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
