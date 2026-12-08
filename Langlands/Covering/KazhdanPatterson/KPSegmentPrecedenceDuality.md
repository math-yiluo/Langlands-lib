# Smooth duality reverses segment precedence

This module shows that passing to dual segments
\(\Delta\mapsto\Delta^\vee\) reverses precedence of genuine cuspidal
segments. It also reverses weak precedence when the reducibility exponents
are unique. Along the way it relates weak equivalence of segments to
finite determinant twists of their supports.

## Setting

Let \(F\) be a nonarchimedean local field and \(n\) a natural number with
`hn : (n : F) ≠ 0`; `hA` says that every element of \(\mu_n(F)\)
(`rootsOfUnity n F`) has \(n\)-th power \(1\). For every rank \(s\), the
cover of \(\mathrm{GL}_s(F)\) is the central extension by \(\mu_n(F)\)
defined by the cocycle `(K s).pointwiseMul (determinantTwist H c)`. Here
`D s` is an open local splitting of it. `ε` is a faithful character of
\(\mu_n(F)\) fixing the genuine representations.

A cuspidal segment (`KPCuspidalSegment … ε`) has an irreducible
quasicuspidal base \(\rho\) of rank \(r_0>0\) whose step is a reducibility
exponent, a start \(a\) and a length \(\ell\); it presents
\([a,a+\ell-1]_\rho\). Its support is the set of ranked isomorphism classes
of its members. Several presentations may have the same support. The
Library defines the relations on presentations through supports (module
`KPSegmentRelations`):

- `IsLinked Δ₁ Δ₂`: neither support contains the other, and their union
  is the support of a cuspidal segment.
- `Precedes Δ₁ Δ₂`: the pair is linked, and there are a presentation
  \(\delta_1\) of the support of \(\Delta_1\) and an interval
  \(\delta_1\)`.interval a₂ ℓ₂` on the same base and step that presents the
  support of \(\Delta_2\). Writing \(a_1,\ell_1\) for the start and length
  of \(\delta_1\), these satisfy \(a_1<a_2\),
  \(a_1+\ell_1<a_2+\ell_2\) and \(a_2\le a_1+\ell_1\).
- `IsWeaklyEquivalent Δ₁ Δ₂`: there are presentations of the two supports
  with the same rank, start and length whose bases are weakly equivalent
  (`IsKPWeaklyEquivalent`, that is, \(\rho_1\chi\cong\rho_2\) for a finite
  character \(\chi\) of \(F^\times\)).
- `WeaklyPrecedes Δ₁ Δ₂`: some \(\delta_1\) weakly equivalent to
  \(\Delta_1\) precedes \(\Delta_2\).

`KPCuspidalSegment.contragredient` (module `KPCuspidalSegmentDuality`)
sends \([a,b]_\rho\) at \(\varepsilon\) to \([-b,-a]_{\rho^\vee}\) at
\(\varepsilon^{-1}\), with the same step. `KPReducibilityExponentUnique … ε`
says that an irreducible genuine representation has at most one
reducibility exponent.

## Results

All are in the namespace `KPCuspidalSegment`.

- `Precedes.of_support_eq` and `WeaklyPrecedes.of_support_eq`: if
  \(\Delta\) (weakly) precedes \(\Xi\), and \(\Delta',\Xi'\) have the same
  supports as \(\Delta,\Xi\), then \(\Delta'\) (weakly) precedes \(\Xi'\).
- `IsWeaklyEquivalent.exists_determinantTwist_support`: assume
  `KPReducibilityExponentUnique … ε`. If \(\Delta\) and \(\Xi\) are weakly
  equivalent, there is a finite character \(\chi\) (with
  \(\chi(x)^n=1\)) such that the support of \(\Xi\) is the image of the
  support of \(\Delta\) under `KPSegment.supportClassDeterminantTwist`.
- `isWeaklyEquivalent_of_determinantTwist_support`: conversely, if the
  support of \(\Xi\) is such an image, then \(\Delta\) and \(\Xi\) are
  weakly equivalent. This direction needs no uniqueness.
- `Precedes.determinantTwist`: if \(\Delta\) precedes \(\Xi\), then
  \(\Delta\chi\) precedes \(\Xi\chi\) (`KPCuspidalSegment.determinantTwist`).
- `support_bidual`: \((\Delta^\vee)^\vee\) has the support of \(\Delta\).
- `Precedes.contragredient`: if \(\Delta\) precedes \(\Xi\), then
  \(\Xi^\vee\) precedes \(\Delta^\vee\).
- `IsWeaklyEquivalent.contragredient` carries weak equivalence to the
  dual segments under uniqueness of the reducibility exponents at
  \(\varepsilon\).
- `isWeaklyEquivalent_of_contragredient` reflects weak equivalence from
  the dual segments under uniqueness of the reducibility exponents at
  \(\varepsilon^{-1}\) and \((\varepsilon^{-1})^{-1}\).
- `WeaklyPrecedes.contragredient`: assume
  `KPReducibilityExponentUnique … ε`. If \(\Delta\) weakly precedes \(\Xi\),
  then \(\Xi^\vee\) weakly precedes \(\Delta^\vee\).

## Proof

**Support invariance.** The definitions of precedence and weak precedence
refer to \(\Delta_1\) and \(\Delta_2\) only through their supports.

**Weak equivalence and twists.** Take presentations
\([a,b]_{\rho}\) with step \(s\) and \([a,b]_{\rho'}\) with step \(s'\) of the
two supports, and an isomorphism \(\rho\chi\cong\rho'\). By
`IsKPReducibilityExponent.determinantTwist` and
`IsKPReducibilityExponent.of_baseIso` (module `KPFiniteTwistSegment`),
\(s\) is a reducibility exponent of \(\rho'\). Uniqueness gives \(s=s'\).
The second presentation then has the support of the twist by \(\chi\) of the
first, and `KPSegment.support_determinantTwist` computes that support. For
the converse, the twist of \(\Delta\) by \(\chi\) presents the support of
\(\Xi\), and its base is \(\rho\chi\) itself.

**Twisting a preceding pair.** The map on ranked classes given by twisting
with \(\chi\) is injective, because twisting with \(\chi^{-1}\) is a left
inverse (`KPSegment.supportClassDeterminantTwist_leftInverse`). It
therefore preserves and reflects inclusions of supports and maps unions to
unions. Twisting the presentations \(\delta_1\) and
\(\delta_1\)`.interval a₂ ℓ₂` keeps the starts and lengths.

**Duality.** Members of a cuspidal segment are admissible
(`KPSegment.member_isAdmissible`). The smooth bidual of an admissible
representation is isomorphic to it (`SmoothRep.bidualIso`, with
`kpCover_compactOpenCofinal`). So the dual map on ranked classes is an
involution on supports. By `KPSegment.support_contragredient` it takes the
support of \(\Delta\) to that of \(\Delta^\vee\), so it preserves and
reflects inclusions and maps unions to unions. Hence linked pairs go to
linked pairs. If \(\delta_1=[a_1,a_1+\ell_1-1]\) and the interval
\([a_2,a_2+\ell_2-1]\) present \(\Delta\) and \(\Xi\), the dual of the
interval presents \(\Xi^\vee\) and starts at \(1-a_2-\ell_2\). The
interval on the dual line starting at \(1-a_1-\ell_1\) with length \(\ell_1\)
presents \(\Delta^\vee\). The inequalities
\(1-a_2-\ell_2<1-a_1-\ell_1\), \(1-a_2<1-a_1\) and \(1-a_1-\ell_1\le 1-a_2\)
follow from the original ones.

For weak equivalence, exponent uniqueness gives a finite character
\(\chi\) identifying the two supports by a determinant twist. The smooth
dual of a twist by \(\chi\) is the twist of the smooth dual by
\(\chi^{-1}\), which gives weak equivalence on the dual supports. Applying
this to weakly equivalent dual segments gives weakly equivalent bidual
supports. Uniqueness at the bidual character expresses that equivalence
by a determinant twist, and `support_bidual` identifies the bidual
supports with the original supports.

**Weak precedence.** Suppose \(\Delta\) is weakly equivalent to \(A\) and
\(A\) precedes \(\Xi\). By uniqueness, \(A\) has the support of
\(\Delta\chi\) for a finite \(\chi\), so \(\Delta\chi\) precedes \(\Xi\), and
\(\Xi^\vee\) precedes \((\Delta\chi)^\vee\). The isomorphism
\((V\chi)^\vee\cong V^\vee\chi^{-1}\) (`SmoothRep.contragredientTwistIso`)
shows that \((\Delta\chi)^\vee\) has the support of
\(\Delta^\vee\chi^{-1}\). Twisting this preceding pair by \(\chi\) shows
that \(\Xi^\vee\chi\) precedes a segment with the support of
\(\Delta^\vee\). Finally \(\Xi^\vee\) is weakly equivalent to
\(\Xi^\vee\chi\).

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), registered as
`kaplan-lapid-zou-2023-classification` (SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`).

- Definition 7.1, p. 1082 (PDF p. 42): segments and
  \(\Delta^\vee=[-b,-a]_{\rho^\vee}\).
- Definition 7.3, p. 1082 (PDF p. 42): weakly equivalent segments; weak
  equivalence of representations is Definition 4.2, p. 1063 (PDF p. 23).
- p. 1083 (PDF p. 43): linked segments, precedence
  (\(a_2>a_1\), \(b_2>b_1\), \(b_1+1\ge a_2\)), weak linkage and weak
  precedence.
- Proposition 6.10 (2), p. 1081 (PDF p. 41): uniqueness of the reducibility
  exponent \(s_\rho\), which the Library states as
  `KPReducibilityExponentUnique`.

The paper does not state the reversal of (weak) precedence under duality;
it is the covering analogue of the linear fact and is used for the
enumeration of \(\mathfrak m^\vee\) in Theorem 7.5, p. 1084 (PDF p. 44).
