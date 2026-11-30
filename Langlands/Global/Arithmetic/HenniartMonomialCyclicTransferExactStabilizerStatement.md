# Cyclic transfer of monomial associations under the Proposition 4.8 datum

`Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerStatement.{uK, uW, uP}`
is a proposition definition in the module
`Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerStatement`.
It is `Langlands.Global.HenniartMonomialCyclicTransferStatement` restricted to
Hecke characters that carry the hypotheses of Harris 1998, Proposition 4.8, in
the exact-stabilizer form, with even real degree and weights at distance at
least two: `Harris.IsProposition48ExactStabilizerSpacedDatum`. The conclusion
is unchanged.

## Objects and hypotheses

All binders, instances and hypotheses of
`HenniartMonomialCyclicTransferStatement` are kept, in the same order:

- an arithmetic fundamental class family `c` with restriction law `h`;
- CM number fields `F`, `E` and `D` in `Type` with compatible embeddings into a
  finite Galois extension `L/F` (scalar towers `F → E → L` and `F → D → L`),
  the extension `E/F` Galois of prime degree, and the compactness instances for
  `AdeleQuotient F` and `AdeleQuotient E`;
- a Hecke character `ξ` of `D` that is relatively regular over `F` and
  conjugate-inverse, and a cuspidal class `π` of `GL_{r+1}(𝔸_F)` that is a weak
  automorphic induction of `ξ`.

The proposition adds the following.

- A number field `Lg` in `Type` with algebras `F → Lg`, `D → Lg` and
  `Lg → L` and the scalar towers `F → D → Lg`, `F → Lg → L` and
  `D → Lg → L`. The field `E` is not required to lie in `Lg`.
- A `p`-adic field `K : PadicField.{uK} p`, an extension `K'` of `K`, a
  reciprocity family `e` of `K`, two characters `χ` and `χs` of `K'`, an
  intermediate field `K₀` of `F/ℚ`, and two place data
  `P Ps : Harris.PlaceDatum K K' F D Lg`.
- The two premises of `Harris.Proposition48ExactStabilizerSpacedStatement`:
  `NormalizedReciprocity K e` and
  `Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ`, for the
  triple `F ⊆ D ⊆ Lg` in place of Harris's `E ⊆ E' ⊆ L`. The spaced datum is
  the conjunction of `Harris.IsProposition48ExactStabilizerDatum e χ χs K₀ P Ps ξ`,
  `Harris.HasEvenRealDegree F` (the maximal totally real subfield of `F` has
  even degree over `ℚ`) and `Harris.IsRelativelySpaced F ξ` (at two distinct
  archimedean places of `D` above the same archimedean place of `F`, the
  components of `ξ` differ by more than a power of the rotation character with
  exponent of absolute value at most one, i.e. their weights are at distance
  at least two). The datum
  `Harris.IsProposition48ExactStabilizerDatum` says,
  among its nineteen conjuncts, that `K₀` is an imaginary quadratic field in
  which `p` splits, that `Lg` is the normal closure of `D/F`, that the places
  `P.v` and `Ps.v` of `F` lie above `p`, have compatible completion
  isomorphisms with `K` and a unique place of `Lg` above each of them and above
  their complex conjugates, and that `Ps.v` differs from `P.v` and from its
  complex conjugate;
  that the Weil character of `χs` satisfies Harris's condition (4.12)
  (`GeneralPosition.HasExactWeilStabilizer`); that `ξ` is algebraic after the
  twist of parity `[D : F] - 1`, relatively regular and conjugate-inverse; and
  that the local components of `ξ` at the places of `D` in `P` and `Ps` are
  `χ` and `χs` under the completion isomorphisms.

Relative regularity and conjugate inversion of `ξ` thus appear twice, once as
in the published proposition and once inside the datum.

## Conclusion

As in `HenniartMonomialCyclicTransferStatement`, the proposition asserts the
existence of families `πE` and `A` on the same finite index set `Fin k` with
the following properties.

- Each `A i` is an irreducible unitary complex representation of `W_{L/E}`
  (universe `uW`) weakly associated with the positive-rank cuspidal class
  `πE i` of `E`.
- The direct sum `⨁ i, A i` is equivariantly linearly isomorphic to
  `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` (`inducedReciprocityRepresentation`)
  restricted along the intermediate-field inclusion `W_{L/E} → W_{L/F}`.
- The multiset `Finset.univ.val.map πE` is unitary isobaric data and a weak
  base change of the singleton data of `π`.

The multiset and the direct sum count every index, including repetitions. The
universes `uK` (the local field), `uW` (Weil representation carriers) and `uP`
(automorphic spectral presentations) are independent; the inspected level
parameters are `[uK, uW, uP]`.

## Provenance

In the proof of Proposition 4.8, Harris restricts the monomial induction
`Ind_{E'/E} ξ` to each field `E_i` of a tower `E = E_t ⊂ ⋯ ⊂ E_0 = Ẽ` inside
the normal closure `Ẽ` of `E'/E`, with cyclic steps of prime degree, and
attaches to every Mackey constituent `I(a, i, ξ)` a cuspidal representation
`Π(a, i)` weakly associated with it, because the character `a(ξ) ∘ N` satisfies
hypotheses (i)–(iii) of the proposition relative to `E_i`; the representation
over the lower field is then built from the upper ones. The present
proposition asks for such constituentwise associations, together with the
weak base change of `π`, at a prime cyclic step `E/F`, for characters that
carry the datum of Proposition 4.8. When `E` lies in `Lg` it is a step of the
kind Harris uses; when it does not, `E` is not a field of Harris's tower. The
weak base change is that of Arthur–Clozel, Chapter III. The proposition is
formulated for the globalization in Henniart's construction; it is not a
statement of these papers.

The two clauses of even real degree and weights at distance at least two are
those of `Harris.Proposition48ExactStabilizerSpacedStatement`, the form of
Proposition 4.8 that the construction reaches when it takes the theorem of
Clozel and Kottwitz in the form with multiplicity of Henniart 2001, §5.5, as
input. The fields of Henniart's construction contain the real quadratic field
of his §5.1, so they have even real degree. The clauses pass to the Mackey
children of the induction (`Harris.Proposition48Problem.IsSpaced.of_auxiliaryMackeyChild`).
`Langlands.Global.henniartHarrisDatumSpaced` proves that Henniart's
realization admits a datum with both spacing properties in the
general-position form `Harris.IsProposition48SpacedDatum`.

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p* (1998), Proposition 4.8, p. 201, its proof, pp. 201–203, and
  condition (4.12) in the proof of Lemma 4.7, p. 204. Registered source
  `harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
  [Registered original](../../../notes/henniart/sources.md#ha98)
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n)
  sur un corps p-adique* (2000), §2.2, pp. 443–444, and §3.4, p. 449.
  Registered source `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
  [Registered original](../../../notes/henniart/sources.md#h00)
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor.
  Nombres Bordeaux 13 (2001), §5.1, printed p. 177 (the real quadratic field in
  the fields of the construction), and §5.5, printed pp. 178–179 (the theorem
  with multiplicity). Registered source
  `henniart-2001-langlands-locale-gln-jtnb`, SHA-256
  `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
  Theory of the Trace Formula* (1989), Chapter III, Definition 4.1 and
  Theorem 4.2, pp. 202–203. Registered source
  `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  [Cyclic transfer formulation](../../Automorphic/Unramified/IsobaricCyclicTransferStatement.md)

The datum and its nineteen conjuncts are described in
[the exact-stabilizer datum](HarrisProposition48ExactStabilizerData.md), the two
added clauses in [the spaced data](HarrisProposition48SpacedData.md) and
[the statements with multiplicity](HarrisProposition48MultiplicityStatement.md),
and the unrestricted proposition in
[the published cyclic transfer statement](HenniartMonomialCyclicTransferStatement.md).
