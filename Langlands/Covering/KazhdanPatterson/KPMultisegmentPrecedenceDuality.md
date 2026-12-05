# Permitted enumerations of the dual multisegment

If \(\Delta_1,\dots,\Delta_k\) is a permitted enumeration of a genuine
multisegment \(\mathfrak m\), so that no \(\Delta_i\) weakly precedes a later
\(\Delta_j\), then \(\Delta_k^\vee,\dots,\Delta_1^\vee\) is a permitted
enumeration of \(\mathfrak m^\vee\). This module proves this when the
reducibility exponents are unique at the inverse character.

## Setting

Let \(F\) be a nonarchimedean local field and \(n\) a natural number with
`hn : (n : F) ≠ 0`; `hA` says that every element of \(\mu_n(F)\) has
\(n\)-th power \(1\). For every rank \(s\), the cover of
\(\mathrm{GL}_s(F)\) is defined by the cocycle
`(K s).pointwiseMul (determinantTwist H c)`, and `D s` is an open local
splitting of it. `ε` is a faithful character of \(\mu_n(F)\) fixing the
genuine representations.

`KPCuspidalSegment.WeaklyPrecedes` is weak precedence of cuspidal
segments (module `KPSegmentRelations`). `IsPrecedenceOrdered` says of an
enumeration that no earlier segment weakly precedes a later one.
`d.contragredientReverse` (module `KPMultisegmentDualOrdering`) is the
enumeration at \(\varepsilon^{-1}\) whose \(i\)-th entry is the dual of the
entry of `d` at the reversed position. `KPReducibilityExponentUnique … ε`
says that every irreducible genuine representation for \(\varepsilon\) has
at most one reducibility exponent.

## Results

- `KPCuspidalSegment.weaklyPrecedes_of_contragredient`: assume
  `KPReducibilityExponentUnique … ε.inverse`. If \(\Delta^\vee\) weakly
  precedes \(\Xi^\vee\), then \(\Xi\) weakly precedes \(\Delta\).
- `KPMultisegmentOrdering.IsPrecedenceOrdered.contragredientReverse`:
  assume `KPReducibilityExponentUnique … ε.inverse`. If `d` is precedence
  ordered, so is `d.contragredientReverse`.

## Proof

`KPCuspidalSegment.WeaklyPrecedes.contragredient` (module
`KPSegmentPrecedenceDuality`), applied at the character
\(\varepsilon^{-1}\), shows that \((\Xi^\vee)^\vee\) weakly precedes
\((\Delta^\vee)^\vee\). These double duals are segments for
\((\varepsilon^{-1})^{-1}\), which equals \(\varepsilon\) but not
definitionally, so they are transported along that equality. Transport
keeps supports and weak precedence. By `KPCuspidalSegment.support_bidual`
the double duals have the supports of \(\Xi\) and \(\Delta\).
`WeaklyPrecedes.of_support_eq` then gives that \(\Xi\) weakly precedes
\(\Delta\).

For the enumeration, take positions \(i<j\) and suppose the \(i\)-th entry
of the reversed dual weakly precedes its \(j\)-th entry. These entries are
the duals of the entries of `d` at the reversed positions \(\bar i>\bar j\).
By the first result the entry at \(\bar j\) weakly precedes the entry at
\(\bar i\). This contradicts the hypothesis on `d`, since \(\bar j<\bar i\).

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), registered as
`kaplan-lapid-zou-2023-classification` (SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`).
Weak precedence is defined on p. 1083 (PDF p. 43). Theorem 7.5, p. 1084
(PDF p. 44), requires enumerations in which \(\Delta_i\) does not weakly
precede \(\Delta_j\) for \(i<j\), and states
\(Z(\mathfrak m)^\vee_\omega\simeq Z(\mathfrak m^\vee)_{\omega^{-1}}\). The
uniqueness of the reducibility exponent is Proposition 6.10 (2), p. 1081
(PDF p. 41). The reversal of permitted enumerations is not stated
separately in the paper.
