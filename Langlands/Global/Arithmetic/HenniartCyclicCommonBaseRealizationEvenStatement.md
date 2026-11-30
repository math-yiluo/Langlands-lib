# Common CM bases of even real degree for the two sides of a cyclic step

The module
`Langlands.Global.Arithmetic.HenniartCyclicCommonBaseRealizationEvenStatement`
defines one proposition,
`Langlands.Global.HenniartCyclicCommonBaseRealizationEvenStatement.{uK}`, and
proves nothing.

It is the proposition
`Langlands.Global.HenniartCyclicCommonBaseRealizationStatement.{uK}` (module
`Langlands.Global.Arithmetic.HenniartCyclicCommonBaseRealizationStatement`) with
one more conjunct at the end of its conclusion:
`Harris.HasEvenRealDegree F`. Binders, universes and all other conjuncts are
unchanged, in the same order.

## The statement

For every prime `p`, cyclic prime-degree step `S` of p-adic fields, and finite
extensions `B` of `S.base` and `T` of `S.top`, there are CM number fields `F`
and `E` in `Type`, with `E/F` Galois of degree `S.degree`, a finite place `v`
of `F` and the unique place `w` of `E` above it, both of residue
characteristic `p`, and ring isomorphisms `ι : F_v ≃+* S.base.Carrier` and
`κ : E_w ≃+* S.top.Carrier`, continuous in both directions for the canonical
local topologies, such that:

- the completion square commutes:
  `κ (FiniteExtension.completionMap v w.1 x) = S.embedding (ι x)` for every
  `x : F_v`;
- `Harris.HasCommonBaseConfigurations S.base B v ι` and
  `Harris.HasCommonBaseConfigurations S.top T w.1 κ` hold: for every
  subextension of `B` (resp. `T`) there is a paired-place configuration of
  Harris (1998), Proposition 4.8, over `F` at `v` (resp. over `E` at `w`),
  compatible with `ι` (resp. `κ`);
- `Harris.HasEvenRealDegree F`: the maximal totally real subfield of `F` has
  even degree over `ℚ` (definition in the module
  `Langlands.Global.Arithmetic.HarrisProposition48SpacedData`).

The Markdown of `HenniartCyclicCommonBaseRealizationStatement` describes the
first two items in detail. By `Harris.HasEvenRealDegree.of_algebra`, the last
item passes to `E` and to every CM field of the paired-place configurations
over `F`.

## Provenance

The first eleven conjuncts are those of the published statement, whose
Markdown gives their sources (Henniart 2000, §3.3; Harris 1998, §4). The
added conjunct records a property of the common CM base in Henniart's
globalization.

- Henniart (2001), §5.1 (printed p. 177): the fields of the construction are
  of the form `F₊ I R`, with `F₊` totally real, `I` imaginary quadratic and
  `R` a real quadratic field split at `p` and linearly disjoint from `F₊`. So
  the common CM base contains a real quadratic field, and its maximal totally
  real subfield `F₊ R` has even degree over `ℚ`: this is
  `Harris.HasEvenRealDegree`.
- Henniart (2001), §5.5 (printed pp. 178–179), states the theorem of Clozel
  and Kottwitz in the form with multiplicity (for cuspidal representations
  that are conjugate self-dual, algebraic and regular at infinity, and a
  discrete series at a finite place split in `I`); §§5.7–5.11 (printed
  pp. 179–182) carry out with it the argument of Harris (1998), §4, which
  includes Proposition 4.8, over the fields of §5.1. The Library states that
  input as
  `Langlands.GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement`,
  over CM base fields of even real degree and for classes of regular highest
  weight, and Proposition 4.8 with this input as
  `Harris.Proposition48ExactStabilizerSpacedStatement` (module
  `Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement`).
  Its hypothesis `Harris.IsProposition48ExactStabilizerSpacedDatum` asks the
  base field of the datum to satisfy `Harris.HasEvenRealDegree`; the added
  conjunct gives this for the bases `F` and `E` of the configurations of
  this statement.

The statement is not proved in this module. The construction of
`henniartCyclicCommonBaseRealization` (module
`Langlands.Global.Arithmetic.HenniartCyclicCommonBaseRealizationProof`),
which proves the published statement, gives such a base: the base field `F`
is the preimage of `S.base` in one CM rational Galois model, which contains a
square root of a positive rational number that is not a square, so
`Harris.hasEvenRealDegree_of_sq_pos` applies to it.

## Sources

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
  un corps p-adique*, Invent. Math. 139 (2000), §3.3, p. 449. Registered source
  `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor.
  Nombres Bordeaux 13 (2001), §5.1 (printed p. 177), §5.5 (printed
  pp. 178–179) and §§5.7–5.11 (printed pp. 179–182). Registered source
  `henniart-2001-langlands-locale-gln-jtnb`, SHA-256
  `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), §4, pp. 200–201, and Proposition 4.8.
  Registered source `harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
