# Enumerations of the dual multisegment

This module dualizes enumerations of genuine multisegments segment by
segment, in the same order or in reverse order. It shows that both
enumerations present the dual multisegment
\(\mathfrak m^\vee=\Delta_1^\vee+\dots+\Delta_k^\vee\).

## Setting

Let \(F\) be a nonarchimedean local field and \(n\) a natural number with
`hn : (n : F) ≠ 0`; `hA` says that every element of \(\mu_n(F)\) has
\(n\)-th power \(1\). For every rank \(s\), the cover of
\(\mathrm{GL}_s(F)\) is defined by the cocycle
`(K s).pointwiseMul (determinantTwist H c)`, and `D s` is an open local
splitting of it. `ε` is a faithful character of \(\mu_n(F)\) fixing the
genuine representations.

A multisegment `KPMultisegment … ε` is a multiset of cuspidal segment
presentations (`KPCuspidalSegment … ε`). For multisegments:

- `SameSegments m m'` says that the multisets of supports agree;
- `IsWeaklyEquivalent m m'` says that the occurrences can be matched in
  pairs of weakly equivalent segments;
- `IsContragredient m m'`, for `m'` at the inverse character
  \(\varepsilon^{-1}\), says that the multiset of supports of `m'` is the
  multiset of supports of the dual segments of `m`.

An enumeration `KPMultisegmentOrdering … ε r` is a finite family
`segments : Fin length → KPCuspidalSegment … ε` of total degree \(r\).
`multisegment` is its multiset of segments. `IsPrecedenceOrdered` says
that no earlier segment weakly precedes a later one, the condition of
Theorem 7.5.

## Results

- `KPCuspidalSegment.isWeaklyEquivalent_of_support_eq`: two cuspidal
  segments with the same support are weakly equivalent.
- `KPMultisegment.SameSegments.isWeaklyEquivalent`: two multisegments with
  the same multiset of supports are weakly equivalent.
- `KPMultisegmentOrdering.contragredient d` is the enumeration at
  \(\varepsilon^{-1}\) whose \(i\)-th segment is the dual
  `(d.segments i).contragredient`. It has the same length and total degree.
- `KPMultisegmentOrdering.contragredientReverse d` is the enumeration at
  \(\varepsilon^{-1}\) whose \(i\)-th segment is the dual of the segment in
  the reversed position `i.rev`.
- `contragredient_multisegment`: the multisegment of
  `d.contragredient` is the image of `d.multisegment` under
  `KPCuspidalSegment.contragredient`.
- `contragredientReverse_multisegment`: reversal does not change the
  multisegment, so `d.contragredientReverse` and `d.contragredient` have
  the same multisegment.
- `isContragredient_contragredient`: `d.multisegment.IsContragredient`
  holds for the multisegment of `d.contragredient`.
- `sameSegments_contragredient_of_isContragredient`: if `d'` at
  \(\varepsilon^{-1}\) satisfies `d.multisegment.IsContragredient
  d'.multisegment`, then `d.contragredient` and `d'` have the same multiset
  of supports.
- `exists_contragredient_ordering`: suppose every multisegment at
  \(\varepsilon^{-1}\) has an enumeration that is `IsPrecedenceOrdered`.
  Then for every `d` there is an enumeration `d'` at \(\varepsilon^{-1}\)
  of the same total degree that is precedence ordered and satisfies
  `d.multisegment.IsContragredient d'.multisegment`.

## Proof

For segments with equal supports, the first presentation serves for both
sides of the definition of weak equivalence. Its base is weakly equivalent
to itself, by `isKPWeaklyEquivalent_of_iso` applied to the identity. For
multisegments, equality of the mapped multisets gives `Multiset.Rel` for
equality of supports, which is then weakened to weak equivalence.

The multisegment of an enumeration is the multiset of the list
`List.ofFn d.segments`. Mapping commutes with `List.ofFn`, which gives
`contragredient_multisegment`. Reversal permutes the list by
`Fin.revPerm`, which does not change the multiset. `IsContragredient`
compares the supports of `KPCuspidalSegment.contragredient` applied to the
segments with the supports of the given dual multisegment. For
`d.contragredient` both sides are the same multiset. For another `d'` the
two equalities combine. For the existence statement, the hypothesis
applied to the multisegment of `d.contragredient` gives an enumeration
with that multisegment. Its total degree is that of `d`, by
`multisegment_degree`.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), registered as
`kaplan-lapid-zou-2023-classification` (SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`).
In §7.2, p. 1083 (PDF p. 43), the dual multisegment is
\(\mathfrak m^\vee=\Delta_1^\vee+\dots+\Delta_k^\vee\) and weak equivalence of
multisegments is defined by matching weakly equivalent segments.
Theorem 7.5, p. 1084 (PDF p. 44), uses enumerations in which
\(\Delta_i\) does not weakly precede \(\Delta_j\) for \(i<j\), and states
\(Z(\mathfrak m)^\vee_\omega\simeq Z(\mathfrak m^\vee)_{\omega^{-1}}\). The
enumerations of this module present \(\mathfrak m^\vee\). The module
`KPMultisegmentDualAssembly` uses the reversed one in its reduction of that
identity.
