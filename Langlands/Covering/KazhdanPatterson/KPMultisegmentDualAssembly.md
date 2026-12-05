# Reduction of genuine multisegment duality to reverse products

Theorem 7.5 of Kaplan, Lapid and Zou states
\(Z(\mathfrak m)^\vee_\omega\simeq Z(\mathfrak m^\vee)_{\omega^{-1}}\) and
\(L(\mathfrak m)^\vee_\omega\simeq L(\mathfrak m^\vee)_{\omega^{-1}}\). This
module derives these identities, in the form
`KPMultisegmentContragredientAtRank`, from four hypotheses:

1. the classification assertions of Theorem 7.5 at the inverse coefficient
   character;
2. the segment identities of Proposition 7.2;
3. uniqueness of reducibility exponents at the inverse coefficient
   character;
4. a property of products in reverse order, `HasReversedConstituents`. For
   a permitted enumeration \(\Delta_1,\dots,\Delta_k\), it identifies the
   irreducible head of \((Z(\Delta_k)\times\dots\times Z(\Delta_1))_\omega\)
   with \(Z(\mathfrak m)_\omega\). It identifies the irreducible socle of
   \((L(\Delta_k)\times\dots\times L(\Delta_1))_\omega\) with
   \(L(\mathfrak m)_\omega\).

The module proves neither the classification nor `HasReversedConstituents`;
both are hypotheses of its final theorems.

## Setting

Let \(F\) be a nonarchimedean local field and \(n\) a natural number with
`hn : (n : F) ≠ 0`; `hA` says that every element of \(\mu_n(F)\) has
\(n\)-th power \(1\). For every rank \(s\), the cover of
\(\mathrm{GL}_s(F)\) is defined by the cocycle
`(K s).pointwiseMul (determinantTwist H c)`, and `D s` is an open local
splitting of it. `ε` is a faithful character of \(\mu_n(F)\) fixing the
genuine representations.

An enumeration `d : KPMultisegmentOrdering … ε r` is a finite family of
genuine cuspidal segments \(\Delta_1,\dots,\Delta_k\) whose degrees sum to
\(r\). `d.IsPrecedenceOrdered` says that no \(\Delta_i\) weakly precedes a
later \(\Delta_j\); such enumerations are called permitted. For a character
\(\omega\) of the centre of the cover of \(\mathrm{GL}_r(F)\), the module
`KPMultisegmentProduct` defines:

- `d.IsCompatible ω`: \(\omega\) is compatible with the multisegment of `d`;
- `d.IsSocleProduct ω P`: \(P\) is the ordered product
  \((Z(\Delta_1)\times\dots\times Z(\Delta_k))_\omega\) along `d`;
- `d.IsZelevinskySocle ω X`: `d` is permitted, and \(X\) is the irreducible
  socle of some \(P\) with `d.IsSocleProduct ω P`;
- `IsCosocleProduct` and `IsLanglandsHead` likewise, with the
  \(L(\Delta_i)\) and the irreducible head.

The constituent relations come from the module `ConstituentRelations` and
include uniqueness. `IsIrreducibleHead ρ π` says that \(\pi\) is
irreducible and is a quotient of \(\rho\) by a surjective intertwining map,
and that every surjective intertwining map from \(\rho\) onto an irreducible
representation has the same kernel. `IsIrreducibleSocle ρ π` says that
\(\pi\) is irreducible and embeds into \(\rho\), and that every injective
intertwining map from an irreducible representation into \(\rho\) has the
same image.

The Library statements used as hypotheses are:

- `KPMultisegmentClassificationAtRank … ε r` (module
  `KPMultisegmentClassificationStatement`): the assertions of Theorem 7.5 at
  rank \(r\). Its clauses say that every enumeration has a compatible
  character, that compatibility depends only on the weak equivalence class,
  that the products exist for permitted compatible enumerations, that they do
  not depend on the permitted enumeration, that they have the distinguished
  constituents, and that these classify the irreducibles.
- `KPSegmentContragredientFormulas … Δ` (module
  `KPSegmentContragredientStatement`): the identities of Proposition 7.2 for
  the segment \(\Delta\).
- `KPReducibilityExponentUnique … ε` (module `KPSegmentAlignment`): every
  irreducible genuine representation of positive rank for \(\varepsilon\)
  has at most one reducibility exponent.

`KPMultisegmentContragredientAtRank … ε r` (module
`KPMultisegmentContragredientStatement`) is the rank-\(r\) part of the
target. Let `d` be a permitted enumeration at \(\varepsilon\). Then some
permitted enumeration at \(\varepsilon^{-1}\) has the multisegment
\(\mathfrak m^\vee\). Let `d'` be any such enumeration and \(\omega\) any
character. Then `d` is compatible with \(\omega\) exactly when `d'` is
compatible with \(\omega^{-1}\). Moreover, the contragredient of a
realization of \(Z(\mathfrak m)_\omega\) along `d` realizes
\(Z(\mathfrak m^\vee)_{\omega^{-1}}\) along `d'`, and likewise for \(L\).
`d.contragredientReverse` and `d.contragredient` (module
`KPMultisegmentDualOrdering`) enumerate the dual segments at
\(\varepsilon^{-1}\), in reversed and in the same order respectively.

## Definitions

In the namespace `KPMultisegmentOrdering`:

- `reverse`: the enumeration with the order reversed. Its \(i\)-th entry is
  the entry of `d` at position \(k-1-i\) (`Fin.rev`), and its total degree is
  the same.
- `HasReversedConstituents d`: a proposition about `d` with two clauses.
  Fix \(\omega\) and genuine representations \(P\) and \(X\).
  - If `d.reverse.IsSocleProduct ω P` and `IsIrreducibleHead P X`, then `d`
    is compatible with \(\omega\) and `d.IsZelevinskySocle ω X`.
  - If `d.reverse.IsCosocleProduct ω P` and `IsIrreducibleSocle P X`, then
    `d` is compatible with \(\omega\) and `d.IsLanglandsHead ω X`.

## Results

- `KPMultisegmentOrdering.contragredientReverse_reverse` (simp lemma):
  `d.contragredientReverse.reverse = d.contragredient`.
- `KPMultisegmentOrdering.hasReversedConstituents_of_endpoint_maps`: let
  `d` be permitted and assume `KPMultisegmentClassificationAtRank … ε r`.
  Assume three further hypotheses:
  - `hcompat`: if \(P\) is a socle or cosocle product along `d.reverse` for
    \(\omega\), then `d` is compatible with \(\omega\);
  - `hsocle`: if \(P\) is a socle product along `d` and \(Q\) a socle product
    along `d.reverse` for \(\omega\), and \(Z\) is the irreducible socle of
    \(P\), then there is a surjective map \(Q\to Z\);
  - `hhead`: if \(P\) is a cosocle product along `d` and \(Q\) a cosocle
    product along `d.reverse` for \(\omega\), and \(L\) is the irreducible
    head of \(P\), then there is an injective map \(L\to Q\).

  Then `d.HasReversedConstituents`. In words, the two clauses become
  conditional identifications. Given a socle product \(Q\) along
  `d.reverse` (the reverse product of the \(Z(\Delta_i)\)) with irreducible
  head \(X\), the hypotheses give compatibility of `d` with \(\omega\) and
  identify \(X\) with the distinguished socle \(Z(\mathfrak m)_\omega\) in
  the permitted order. Given a cosocle product \(Q\) along `d.reverse`
  (the reverse product of the \(L(\Delta_i)\)) with irreducible socle
  \(X\), they give compatibility and identify \(X\) with the distinguished
  head \(L(\mathfrak m)_\omega\) in the permitted order. The lemma does not
  assert that the reverse products have irreducible heads or socles: in
  each clause the existence and uniqueness of the endpoint \(X\) are
  premises, carried by the supplied `IsIrreducibleHead` or
  `IsIrreducibleSocle` relation, as in the proof below.
- `kpMultisegmentContragredientAtRank_of_reversed`: assume
  - `KPMultisegmentClassificationAtRank … ε.inverse r`;
  - `KPSegmentContragredientFormulas … Δ` for every cuspidal segment
    \(\Delta\) at \(\varepsilon\);
  - `horder`: for every permitted `d` at \(\varepsilon\),
    `d.contragredientReverse` is permitted;
  - `hreverse`: every permitted enumeration of degree \(r\) at
    \(\varepsilon^{-1}\) satisfies `HasReversedConstituents`.

  Then `KPMultisegmentContragredientAtRank … ε r`.
- `kpMultisegmentContragredientAtRank_of_unique_of_reversed`: the same
  conclusion, with `horder` replaced by
  `KPReducibilityExponentUnique … ε.inverse`.

## Proof

**Reverse products.** Let \(Q\) be a socle product along `d.reverse` for
\(\omega\), with irreducible head \(X\). By `hcompat`, `d` is compatible with
\(\omega\). The existence clause of the classification gives a socle product
\(P\) along `d`. The constituent clause gives its irreducible socle \(Z\).
`hsocle` gives a surjection \(Q\to Z\). Every surjection of \(Q\) onto an
irreducible representation has the kernel of the head, so \(Z\) is
equivalent to \(X\) (`IsIrreducibleHead.nonempty_equiv_of_quotient`).
Transporting the socle relation of \(Z\) along this equivalence
(`IsIrreducibleSocle.of_targetEquiv`) shows that \(X\) is the irreducible
socle of \(P\), that is, `d.IsZelevinskySocle ω X`. The second clause is
dual: it uses the embedding from `hhead`,
`IsIrreducibleSocle.nonempty_equiv_of_subrepresentation` and
`IsIrreducibleHead.of_targetEquiv`.

**Duality.** In degree \(0\) the conclusion is the Library theorem
`kpMultisegmentContragredient_rank_zero` (module
`KPMultisegmentDualRankZero`). In positive degree, `d` is nonempty because
its degrees sum to \(r\). Put `dv := d.contragredientReverse`. It is
permitted by `horder`, and its multisegment is \(\mathfrak m^\vee\)
(`contragredientReverse_multisegment`, `isContragredient_contragredient`).
This proves the existence part. Now let `d'` be a permitted enumeration with
multisegment \(\mathfrak m^\vee\), and let \(\omega\) be a character. The
compatibility equivalence is `isCompatible_iff_of_isContragredient` (module
`KPMultisegmentDualCompatibility`), applied with the classification clause on
weak equivalence classes.

For the socle clause, let \(Z\) be the irreducible socle of a socle product
\(Q\) along `d` for \(\omega\).
`IsSocleProduct.contragredient_of_pos` (module
`KPMultisegmentProductDuality`) uses the segment identities. It shows that
\(Q^\vee\) is a socle product along `d.contragredient` for \(\omega^{-1}\),
and that \(Q\) is admissible. By `contragredientReverse_reverse`,
`d.contragredient` is `dv.reverse`. By
`IsIrreducibleSocle.admissible_contragredient`, with the compact open
subgroups of `kpCover_compactOpenCofinal`, \(Z^\vee\) is the irreducible head
of \(Q^\vee\). Then `hreverse` for `dv` shows that `dv` is compatible with
\(\omega^{-1}\) and that `dv.IsZelevinskySocle ω⁻¹ Z.contragredient`. The
enumerations `dv` and `d'` have the same segments
(`sameSegments_contragredient_of_isContragredient`). So `d'` is compatible
with \(\omega^{-1}\) by the classification. `IsZelevinskySocle.of_sameSegments`
(module `KPMultisegmentDualTransport`) moves the realization to `d'`. The head
clause is the same, with `IsCosocleProduct.contragredient_of_pos`,
`IsIrreducibleHead.admissible_contragredient` and
`IsLanglandsHead.of_sameSegments`.

**Unique exponents.** In the last theorem, `horder` is supplied by
`IsPrecedenceOrdered.contragredientReverse` (module
`KPMultisegmentPrecedenceDuality`) from uniqueness of the reducibility
exponents at \(\varepsilon^{-1}\).

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), registered as
`kaplan-lapid-zou-2023-classification` (SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`).

- Proposition 7.2, p. 1082 (PDF p. 42): for a segment,
  \(Z(\Delta)_\omega=\operatorname{soc}\Pi(\Delta)_\omega=
  \operatorname{cos}\overleftarrow{\Pi}(\Delta)_\omega\) and
  \(L(\Delta)_\omega=\operatorname{cos}\Pi(\Delta)_\omega=
  \operatorname{soc}\overleftarrow{\Pi}(\Delta)_\omega\), where
  \(\overleftarrow{\Pi}(\Delta)_\omega\) is the product of the cuspidal
  members in reverse order. This is the segment case of the reverse-product
  property, and the segment identities assumed here.
- §7.2, p. 1083 (PDF p. 43): the multisegment \(\mathfrak m^\vee\).
- Theorem 7.5, p. 1084 (PDF p. 44): the products \(\zeta(\mathfrak
  m)_\omega\), \(\lambda(\mathfrak m)_\omega\), the constituents
  \(Z(\mathfrak m)_\omega\), \(L(\mathfrak m)_\omega\), and the identities
  \(Z(\mathfrak m)^\vee_\omega\simeq Z(\mathfrak m^\vee)_{\omega^{-1}}\),
  \(L(\mathfrak m)^\vee_\omega\simeq L(\mathfrak m^\vee)_{\omega^{-1}}\).
  The paper proves the first parts as in Mínguez–Sécherre §5.2–5.3 and
  omits the details.

A. Mínguez and V. Sécherre, *Représentations banales de
\(\mathrm{GL}_m(D)\)*, Compositio Math. 149 (2013), 679–704,
[doi:10.1112/S0010437X12000590](https://doi.org/10.1112/S0010437X12000590),
registered as `minguez-secherre-2013-representations-banales` (SHA-256
`ac7fed4c7c0ae8dab1508a8782169ec277cfb0563857174f3e6239d2fe9467c3`). All
three items are on p. 691 (PDF p. 14):

- Remark 5.8: \(\langle\mathfrak m\rangle\) is the unique irreducible
  subquotient of \(\langle\Delta_1\rangle\times\dots\times
  \langle\Delta_r\rangle\) whose Jacquet module for the composition (5.5)
  contains the representation \(\pi_0\) of (5.6).
- Remark 5.9: for an ordered form \((\Delta_1,\dots,\Delta_r)\) of
  \(\mathfrak m\), \(\langle\mathfrak m\rangle\) is the unique irreducible
  quotient of \(\langle\Delta_r\rangle\times\dots\times
  \langle\Delta_1\rangle\). This is the linear form of the first clause of
  `HasReversedConstituents`. The clause for \(L(\mathfrak m)\) is the
  analogous statement with socles and heads exchanged.
- Proposition 5.10: \(\langle\mathfrak m^\vee\rangle\simeq
  \langle\mathfrak m\rangle^\vee\). The proof passes to contragredients in
  the ordered product and its reverse, and the duality part of this module
  follows that argument.
