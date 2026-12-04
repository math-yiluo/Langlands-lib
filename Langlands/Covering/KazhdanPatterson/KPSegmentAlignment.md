# Aligning genuine cuspidal segments on a common line

This module compares segments of genuine cuspidal representations of the covers
`(K r).pointwiseMul (determinantTwist H c)` of `GL_r(F)` (Kaplan, Lapid and Zou,
Definition 7.1 and §7.1). Its results put two segments on one cuspidal line
when the positive reducibility exponent of an irreducible base is unique.

## Uniqueness of the reducibility exponent

`KPReducibilityExponentUnique hn hA K H c D ε` is the proposition that every
irreducible genuine representation `V` of positive rank `r` has at most one
positive reducibility exponent: `IsKPReducibilityExponent … V s` and
`IsKPReducibilityExponent … V t` give `s = t`. Kaplan, Lapid and Zou prove
this uniqueness for irreducible cuspidal representations on p. 1082, after
Proposition 7.2, following Lapid and Mínguez, Lemma A.3; it completes their
Proposition 6.10 (2). The proof below takes a different route.
`IsKPReducibilityExponent` tests
reducibility only against the maps of extensions `m` of the covered Levi of
shape `(r, r)` that it quantifies over. Without such a map it holds for every
positive number, so this proposition is not automatic. The theorems below
supply it from such a map.

`reducibilityExponent_eq_of_leviComparison` proves `s = t` for an irreducible
`V` with positive reducibility exponents `s` and `t`. Its hypotheses are a map
of extensions from the block cocycle of the shape `(r, r)` to the cover of
`GL_{2r}(F)`, skew symmetry of the pairing `H`, the description of its left
radical as the `n`th powers, and the torus formulas for the cocycles. The twist
`W` of `V` by `ν ^ s` is irreducible. The Library's
`exists_compatible_coveredLeviBlockPowerTensor` gives a central character `ω`
compatible with the pair `(V, W)`. `exists_isGenuineMetaplecticTensorProduct`
then gives a metaplectic tensor product `τ` of `V` and `W` for `ω`.
`IsKPReducibilityExponent.eq_of_tensor_at_first` evaluates both reducibility
criteria on `τ` and concludes `s = t`.
`kpReducibilityExponentUnique_of_leviComparison` derives
`KPReducibilityExponentUnique` when such a map exists for every positive
`r`.

## Members and weak equivalence

`KPCuspidalSegment.memberAddTwistIso Δ i j` is an isomorphism from the twist
of the member at position `i` by `ν` to the power `j` times the exponent of
`Δ`, to the member at position `i + j`. It is the composition of real
determinant twists, `kpRealPowerTwistAddIso`, after an identity of real
exponents.

`KPCuspidalSegment.IsWeaklyEquivalent.constituents` assumes
`KPReducibilityExponentUnique`. For weakly equivalent segments `Δ` and `Γ`
(Definition 7.3), it transports the segment socle and head predicates
`IsKPSegmentSocle` and `IsKPSegmentHead` from `Δ` to `Γ`. Both the central
character and the representation are transported along `degree_eq`. Weak
equivalence supplies presentations of `Δ` and `Γ` on a common integer interval
with weakly equivalent bases. `IsKPReducibilityExponent.of_weakEquivalence` and
uniqueness give these bases the same exponent. The proof composes three
transports: `constituents_of_support_eq` from `Δ` to its presentation,
`constituents_of_weakBase` between the two presentations, and
`constituents_of_support_eq` again to `Γ`.

## Intervals and precedence

`KPCuspidalSegment.exists_interval_of_support_subset` assumes
`KPReducibilityExponentUnique`. If the support of `Γ` lies in the support of
`Δ`, then for some integer `b` the presentation `Δ.interval b` with the number
of positions of `Γ` has exactly the support of `Γ`. The supports force equal
ranks (`rank_eq_of_support_subset`). The first member of `Γ` is isomorphic to
the member of `Δ` at some position `j`. The exponents of the bases of `Δ` and
`Γ` remain reducibility exponents of these two members
(`IsKPReducibilityExponent.realPowerTwist`). Then
`IsKPReducibilityExponent.of_weakEquivalence` and uniqueness make them equal.
With equal exponents, `memberAddTwistIso` identifies the member of `Δ` at
position `j + i` with the member of `Γ` at position `i` for every `i`. The
interval of `Δ` that begins at the coordinate of position `j` therefore has
the same members up to isomorphism as `Γ`, hence the same support.

`KPCuspidalSegment.IsLinked.precedes_or_precedes` assumes
`KPReducibilityExponentUnique` and proves that a linked pair is in one of the
two precedence orders of `Precedes`. Both segments lie in the segment `U`
whose support is the union of theirs, so both are intervals on the line of
`U`, beginning at coordinates `a` and `b`. Suppose `a ≤ b`. An inclusion of
the coordinate intervals would give an inclusion of the supports
(`interval_support_eq_image_Ico`), which linking excludes. Hence the ends are
strictly ordered, and then the beginnings are too. Injectivity of
`lineClass` identifies the union of the two coordinate intervals with the
coordinate interval of `U`. So there is no gap between them: `b` is at most
the end of the first interval. These are the inequalities in the definition of
`Precedes`. This is the statement on p. 1083 that linked segments can be
written on a common line, where either the first precedes the second or the
symmetric condition holds.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), doi:10.1090/ert/659. See printed pp.
1081–1083 (PDF pp. 41–43): Proposition 6.10, Definitions 7.1 and 7.3, the
uniqueness of `s_ρ` after Proposition 7.2, and the discussion of linked
segments before Proposition 7.4.

E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general
linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22
(2016), no. 4, 2347–2400, doi:10.1007/s00029-016-0281-7. See Appendix A,
Lemma A.3.
