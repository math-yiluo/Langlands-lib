# The full quasi-split ordinary formula at fixed central character

Arthur, *A stable trace formula I. General expansions*, §6, pp. 83–85,
(6.1)–(6.4), fixes the quasi-split extended integral by transfer of the
invariant one. Here we apply that prescription to the ordinary part of
*A stable trace formula III. Proof of the main theorems*, §3, Proposition
3.1(a) and Corollary 3.2, (3.1) and (3.8), pp. 28–29 and 38–39.

## Inversion and the distinguished summand

`Inclusion.RecursionTranslation.integral` descends the invariant
weighted integral to the image of character projection. Translation
covariance gives the kernel inclusion needed for this descent.
`characterRow` projects an ordinary regular row, and `integral_row`
evaluates the descended map there using the input at the matching
height.

Let $b$ be a basis of the source character space of geometric
distributions and $R_j$ a family of linear forms on the chosen test
space. In the application, $b$ is the full extended basis in source
coordinates and $R_j$ is the proper ambient sum. Write $I$ for the
descended integral. `distinguishedResidual` sets $U_j=I(b_j)-R_j$,
the unique solution of $R_j+U_j=I(b_j)$.
`fullEndoscopic` extends $j\mapsto R_j+U_j$ linearly along $b$.
`fullEndoscopic_eq` proves equality with $I$ by basis extensionality.
`fullEndoscopic_project` evaluates this equality on each projected
argument. The quasi-split hypothesis marks the convention being
applied. The algebra works for any supplied basis and family and
does not construct the full basis or the smaller stable terms.

## Compatibility with an individual transfer

`Inclusion.RecursionTranslation.individual` uses the two equations of
`ArthurIndividualData.Equations` before character projection. On a
single auxiliary fibre they identify the proper sum plus the
supplementary term with the invariant integral on the transferred
argument. When the norm fibre is occupied, compatibility of heights
identifies the input slices. When it is empty the transferred
argument vanishes by its support. Fibre induction extends the equation
by additivity. Consequently, if $b_j$ is the projected transfer of
$\delta$ and $R_j$ is its projected proper sum,
`distinguishedResidual_transfer` identifies $U_j$ with the integral
of a supplied corrected supplementary pair at the auxiliary projection
of $\delta$. The proper sum alone can have a nonzero difference from
the invariant integral.

## Ordinary cuspidal map and compact correction

For the full prescription `quasiSplit_evaluates_iff` characterizes the
zero map on `G.zeroTests T` by (3.1) on every character argument.
Character evaluations separate the ordinary orbital classes.
`quasiSplit_formula` gives uniqueness and a compact representative
for (3.8). It assumes a compact modification with the specified
regular values of $I$ and $I^{\mathcal E}$, surjectivity of the
central lift and compact row bounds for the two modified families.

Subtract the modified rows. On the ambient regular locus their
difference equals the evaluation of the correction, since the
unmodified difference vanishes. Apply `existsUnique_projected`
with zero unmodified input, using zero germs and the subtracted
compact bounds. Regular separation identifies the resulting cuspidal
map with zero. Evaluating the corrected orbital class at an arbitrary
character argument gives the value of the compact representative
minus the difference of the two correction terms in (3.8), including
at singular arguments. This does not require equality of the two
correction maps on representatives.

In `distinguishedResidual_transfer` the supplementary map has full
character with `H'.HeightComparison chart`. The finite comparison
relates the two auxiliary heights and places no additional condition
on the ordinary character basis.
