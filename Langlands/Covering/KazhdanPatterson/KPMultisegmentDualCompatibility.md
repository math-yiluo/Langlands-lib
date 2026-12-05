# Compatible characters of the dual multisegment

This module shows that a character \(\omega\) of the centre is compatible
with a genuine multisegment \(\mathfrak m\) exactly when \(\omega^{-1}\) is
compatible with the dual multisegment \(\mathfrak m^\vee\).

## Setting

Let \(F\) be a nonarchimedean local field and \(n\) a natural number with
`hn : (n : F) ≠ 0`; `hA` says that every element of \(\mu_n(F)\) has
\(n\)-th power \(1\). For every rank \(s\), the cover of
\(\mathrm{GL}_s(F)\) is defined by the cocycle
`(K s).pointwiseMul (determinantTwist H c)`, and `D s` is an open local
splitting of it. `ε` is a faithful character of \(\mu_n(F)\) fixing the
genuine representations.

Let `d : KPMultisegmentOrdering … ε r` be an enumeration of cuspidal
segments of total degree \(r\). Its cuspidal refinement
`d.cuspidalShape` lists the ranks of the members of the segments, in
segment order and then in increasing position. `d.cuspidalFactors` lists
the members themselves. `d.IsCompatible ω`, for a character \(\omega\) of
the centre of the cover of \(\mathrm{GL}_r(F)\), holds in two cases. In the
first, \(d\) is nonempty and, for some comparison of cocycles on the Levi
of the cuspidal shape, the tensor of the restrictions of the cuspidal
factors to the determinant-power preimages satisfies
`CentralCharacterCompatible` for \(\omega\). In the second, \(d\) is empty
and \(\omega\) agrees with \(\varepsilon\) on the kernel \(\mu_n(F)\).
`d.contragredient` (module `KPMultisegmentDualOrdering`) is the
enumeration of the dual segments in the same order, at
\(\varepsilon^{-1}\).

## Results

In the namespace `KPMultisegmentOrdering`:

- `isCompatible_contragredient_iff`: for every character \(\omega\),
  `d.contragredient.IsCompatible ω⁻¹ ↔ d.IsCompatible ω`.
- `isCompatible_iff_of_isContragredient`: assume that, at
  \(\varepsilon^{-1}\) and rank \(r\), compatibility of every character with
  an enumeration depends only on the weak equivalence class of its
  multisegment (hypothesis `hcompat`). If `d'` at \(\varepsilon^{-1}\)
  satisfies `d.multisegment.IsContragredient d'.multisegment`, then
  `d.IsCompatible ω ↔ d'.IsCompatible ω⁻¹`.

The hypothesis `hcompat` is the second clause of the Library's
`KPMultisegmentClassificationAtRank … ε.inverse r`.

## Proof

**Nonempty enumerations.** The dual enumeration has the same cuspidal
shape, so the same comparisons of cocycles apply to both. Write
\(\Delta_i^\vee\) for the dual of the \(i\)-th segment, and
\(t_{i,j}=s_i(a_i^\vee+j)\) for the exponent of its \(j\)-th member, where
\(s_i\) is the step and \(a_i^\vee\) the start of \(\Delta_i^\vee\). Let
\(\bar j\) be the reversed position. Put
\(a_{(i,j)}=t_{i,j}-t_{i,\bar j}\) for the block at position \(j\) of
segment \(i\). The dual of the \(j\)-th member of \(\Delta_i\) is the member
at \(\bar j\) of \(\Delta_i^\vee\) (`KPSegment.memberContragredientIso`).
Twisting it by \(\nu^{a_{(i,j)}}\) gives the member at \(j\)
(`KPSegment.memberTwistIso`). So the cuspidal factors of
`d.contragredient` are isomorphic to the twists by the \(\nu^{a_{(i,j)}}\)
of the duals of the cuspidal factors of `d`. Summing over positions within
each segment gives \(\sum_j t_{i,\bar j}=\sum_j t_{i,j}\), hence
\(\sum r_{(i,j)}a_{(i,j)}=0\). Then:

1. `coveredLeviBlockPowerTensorIso` turns the blockwise isomorphisms into
   an isomorphism of tensors, and `CentralCharacterCompatible.of_equiv`
   transfers compatibility along it.
2. `coveredLeviBlockPowerTensor_realPowerTwist_compatible_iff` removes the
   twists, because the weighted sum of the exponents is zero.
3. `coveredLeviBlockPowerTensor_contragredient_compatible_iff` compares
   the tensor of the duals at \(\omega^{-1}\) with the original tensor at
   \(\omega\). The cuspidal factors are admissible as members of cuspidal
   segments (`KPSegment.member_isAdmissible`).

**Empty enumerations.** \(\omega^{-1}(a)=\varepsilon(a)^{-1}\) for all
\(a\in\mu_n(F)\) if and only if \(\omega(a)=\varepsilon(a)\).

**Other enumerations of the dual.** By
`sameSegments_contragredient_of_isContragredient` and
`KPMultisegment.SameSegments.isWeaklyEquivalent`, the multisegments of
`d.contragredient` and `d'` are weakly equivalent, and `hcompat` applies.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), registered as
`kaplan-lapid-zou-2023-classification` (SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`).
Compatible characters are defined in Remark 4.8 and (4.7), p. 1065
(PDF p. 25). Theorem 7.5, p. 1084 (PDF p. 44), takes a compatible
character \(\omega\) of \(Z(G_{\deg\mathfrak m})\). Its identities
\(Z(\mathfrak m)^\vee_\omega\simeq Z(\mathfrak m^\vee)_{\omega^{-1}}\) and
\(L(\mathfrak m)^\vee_\omega\simeq L(\mathfrak m^\vee)_{\omega^{-1}}\) use
that \(\omega^{-1}\) is compatible with \(\mathfrak m^\vee\). The paper
does not state this separately; this module proves it for the Library's
`IsCompatible`.
