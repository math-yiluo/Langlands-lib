# The cuspidal normalization of the rational Aubert action

Let $G$ be a connected reductive group over a nonarchimedean local field.
Fix the maximal split torus, generic cocharacter and order on the simple
relative roots used in `rationalAubertFunctor`. Suppose $t$ equals the
number of simple roots. In particular one can use this construction on a
standard Levi with $t$ simple roots, taking its own group of rational points.

`rationalCuspidalTerminalIso` identifies the rank-$t$ terminal functor with
the identity on **all** smooth complex representations. Indeed the
removed-root degree is zero. Its only term uses the full parabolic and
the trivial radical by `parabolic_univ_eq_top` and `unipotent_univ_eq_bot`.
The inverse of the identification is the augmentation followed by terminal
projection, as in `Complex.terminalIsoOfDegreeEqZero` of
[RationalFixedLeviComparisonProof](RationalFixedLeviComparisonProof.md).
There is no incoming differential.

On the finite-length full subcategory specified by `rationalFiniteRank`
this restricts to `rationalCuspidalRankIso`. Composing with the restriction
of [the rank comparison](RationalAubertRank.md) gives
`rationalCuspidalAubertIso`, an isomorphism $a:D\simeq 1$ for the assembled
Aubert action on that subcategory. This second identification uses the
rank hypothesis on every irreducible subquotient. Naturality of the two
restricted maps follows by applying the respective naturality equations
to the underlying morphisms in the full subcategories.

For any equivalence $e:C\simeq C^{\mathrm{op}}$ of this rank category,
write $V$ for its forward functor and $W$ for its inverse.
`rationalCuspidalDualIso` gives the composite
$$
D \xrightarrow{a} 1 \xrightarrow{\eta_e} W V
  \xrightarrow{W a^{\mathrm{op}} V} W D^{\mathrm{op}} V .
$$
For the smooth dual with the restricted bidual unit of
[RationalFiniteLengthContragredient](RationalFiniteLengthContragredient.md),
the middle arrow is evaluation. Thus the component on $X$ sends $D X$ to
$X$, then to its bidual, then to the dual of $D(X^\vee)$ by transposing
$a_{X^\vee}$. The construction uses the supplied equivalence and makes no
choice of scalars on simple objects. It also covers an empty root system.

This is the cuspidal part of the comparison in
[the natural involutivity discussion](../../../../notes/aubert/natural-involutivity.md),
section “What a lift must respect”. The construction is derived from the
terminal model and biduality. Compatibility on induction followed by
Jacquet restriction is a separate assertion.
