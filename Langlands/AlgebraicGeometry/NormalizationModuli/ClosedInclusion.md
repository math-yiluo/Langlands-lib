# Closed inclusion along a finite flat family

Let $f:X\to S$, let $I$ be an ideal sheaf on $X$, and let $t:T\to S$.
`VanishesAfter f I t` says that the extension of $I$ to $X\times_S T$ is the
zero ideal. This asks for containment of the entire changed source in $V(I)$
as a closed subscheme.

If $f$ is finite flat and $S$ locally Noetherian, `closed_vanishing_locus`
represents this condition by a closed immersion into $S$. The construction
adapts the affine argument of `exists_finiteFlat_agreement_locus` in
`CubicPolarizationLocus.FiniteFlatAgreement` to a general ideal. Over an affine
base the finite flat algebra of sections is finitely presented as a module,
hence projective. Apply `ClosedFactorizationLocusProof.closedFactorizationLocus`
to the closed subscheme cut out by $I$ after taking the product with the terminal
object over this base. Factorization is equivalent to vanishing by the kernel
criterion for a closed immersion. Pullback pasting proves compatibility with
composition. Vanishing can be checked on the pullbacks of an affine cover by
local equality of ideal sheaves, so `closedLocusFromAffineCharts` glues the
result.

For a general $f$, suppose $V(J)$ is finite flat over $S$.
`closed_inclusion_locus` applies the vanishing condition to the restriction of
$I$ to $V(J)$. Formation of the closed subscheme commutes with base change,
so for any pullback square with map $a:X_T\to X$, the condition is precisely
$a^*I\subseteq a^*J$, where the stars denote extension of ideals. In particular
this construction can test a quadratic containment when the product ideal
on the right defines a finite flat family.
