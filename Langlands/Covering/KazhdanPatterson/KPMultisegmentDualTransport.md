# Transporting distinguished constituents between enumerations

Theorem 7.5 of Kaplan, Lapid and Zou says that the ordered products do not
depend on the permitted enumeration of a multisegment. This module derives
the consequence for the distinguished constituents: \(Z(\mathfrak m)_\omega\)
or \(L(\mathfrak m)_\omega\), realized along one permitted enumeration, is
realized along every compatible permitted enumeration with the same
segments.

## Setting

Let \(F\) be a nonarchimedean local field and \(n\) a natural number with
`hn : (n : F) ≠ 0`; `hA` says that every element of \(\mu_n(F)\) has
\(n\)-th power \(1\). For every rank \(s\), the cover of
\(\mathrm{GL}_s(F)\) is defined by the cocycle
`(K s).pointwiseMul (determinantTwist H c)`, and `D s` is an open local
splitting of it. `ε` is a faithful character of \(\mu_n(F)\) fixing the
genuine representations.

For enumerations `d d' : KPMultisegmentOrdering … ε r` and a character
\(\omega\) of the centre of the cover of \(\mathrm{GL}_r(F)\), the module
`KPMultisegmentProduct` defines:

- `d.IsSocleProduct ω P`: \(P\) is the ordered product
  \((Z(\Delta_1)\times\dots\times Z(\Delta_k))_\omega\) along `d`;
- `d.IsZelevinskySocle ω X`: `d` is precedence ordered, and \(X\) is the
  irreducible socle of some \(P\) with `d.IsSocleProduct ω P`
  (`IsIrreducibleSocle`);
- `IsCosocleProduct` and `IsLanglandsHead` likewise, with the
  \(L(\Delta_i)\) and the irreducible head (`IsIrreducibleHead`).

`KPMultisegmentClassificationAtRank … ε r` states the assertions of
Theorem 7.5 at rank \(r\). Its third clause says that the products exist
for precedence-ordered, compatible enumerations. Its fourth clause says
that they are unique up to isomorphism among precedence-ordered
enumerations with the same multiset of supports (`SameSegments`).

## Results

In the namespace `KPMultisegmentOrdering`:

- `IsZelevinskySocle.of_sameSegments`: assume
  `KPMultisegmentClassificationAtRank … ε r`. Let `d'` be precedence
  ordered and compatible with \(\omega\), and suppose `d` and `d'` have the
  same multiset of supports. If `d.IsZelevinskySocle ω X`, then
  `d'.IsZelevinskySocle ω X`.
- `IsLanglandsHead.of_sameSegments`: the same statement for
  `IsLanglandsHead`.

## Proof

Let \(P\) be the product along `d` whose irreducible socle (or head) is
\(X\). The existence clause gives a product \(P'\) along `d'`. The
independence clause, applied to the precedence-ordered enumerations `d`
and `d'` with the same segments, gives an isomorphism \(P\cong P'\). The
irreducible socle (or head) relation transfers along the corresponding
equivalence of representations (`IsIrreducibleSocle.of_equiv`,
`IsIrreducibleHead.of_equiv`).

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), registered as
`kaplan-lapid-zou-2023-classification` (SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`).
Theorem 7.5, p. 1084 (PDF p. 44): \(\zeta(\mathfrak m)_\omega\) and
\(\lambda(\mathfrak m)_\omega\) depend, up to isomorphism, only on
\(\mathfrak m\) and \(\omega\) and not on the permitted enumeration, and
\(Z(\mathfrak m)_\omega=\operatorname{soc}\zeta(\mathfrak m)_\omega\),
\(L(\mathfrak m)_\omega=\operatorname{cos}\lambda(\mathfrak m)_\omega\).
This module assumes the Library statement of these assertions and does
not prove it.
