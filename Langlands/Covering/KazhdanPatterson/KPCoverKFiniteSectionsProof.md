# Common-domain continuation for compact-finite KP sections

`Langlands.KazhdanPatterson.kpCoverKFiniteSections` proves
[`KPCoverKFiniteSectionsStatement`](KPCoverKFiniteSections.md). The argument combines two
kinds of control. `kpCoverEisensteinInstance` supplies a finite expansion for each
individual intertwiner and the identities for such expansions. The domains common to
all sections come from `kpCoverTorusCommonDomainReduction`, applied to
`coverEisensteinTheorem`, `coverTorusConstantTermCriterion` and
`kpCoverTorusIntertwiningSingularities`.

## Passing to the standard Borel

`kFiniteSections_of_commonDomain` specializes the common-domain statements to the
standard Borel of the general linear group, following the parameter and section
comparisons of [the smooth reduction](KPCoverSmoothSectionsReduction.md). The
self-centralizing subgroup from `kpAdelicTorusMaximalAbelian` gives an extension of the
character to the rational power-center subgroup. A nonzero section gives continuity of
this extension. If every section is zero, the zero families on the entire parameter
space suffice for the existence assertions.

`kpStandardBorelTorusSections_eq` identifies the smooth sections, and
`kpArchimedeanCompact_eq_comap_ofInfinite` identifies the subgroup defining finiteness.
For the intertwiner we also transport the inducing character by the permutation lift and
verify the conjugation and exponent conditions. Pullback by `kpBorelParameterEquiv`
then gives domains in the diagonal parameters. The intertwiner comparison uses the
covolume-one measure and the height twist at the Weyl-transformed parameter.

For Eisenstein series we first choose a positive-size closed matrix representation
and use its family for all evaluations. For any other allowed differential and growth
data, we obtain a second family and its local Fréchet representatives. The continuations
agree on the intersection of their open dense domains by `IsKPEisensteinContinuation.eqOn`.
`IsKPFrechetMeromorphic.congrOn` transfers the local description to the first family.
Thus the choice of common scalar domain precedes the choice of section and of the data
for the Fréchet assertion.

## Keeping the domain when changing coefficients

Let $M$ be any pointwise meromorphic intertwining continuation with domain $D$ for a
compact-finite section. On sufficiently regular parameters, $M$ takes values in the
span of the finitely many compact-finite target sections of the sectionwise expansion.
Indeed, both continuations give the same integral, and the height factor is nonzero.

`expansionOnDomain` applies `exists_independent_expansion_of_continuation` to $M$
itself, using that finite span on the regular region. In a basis selected among the
given sections, the coefficient functionals are finite linear combinations of point
evaluations. The resulting coefficients $b_j$ are meromorphic with the full domain $D$.
The expansion agrees with $M$ on $D$ and represents the integral on a sufficiently
regular region. This avoids intersecting $D$ with a domain depending on the initial
coefficients. In particular every value on the common domain belongs to the submodule
`kpArchimedeanFiniteEisensteinSections` for the conjugate character.

## Functional equation and singularities

At a point $\nu$ of the indicated intersection, `evaluateExpansion` replaces the
expansion by

\[
  M(\nu)+\sum_j (b_j(z)-b_j(\nu))u_j.
\]

This gives the same finite sum as the original expansion in $z$, with the extra
section $M(\nu)$ having coefficient one. Every section in this expression is in the
restricted conjugate space, so its Eisenstein continuation is available on the single
domain $D_Q$. Applying the sectionwise functional equation and setting $z=\nu$ leaves
only the Eisenstein series of $M(\nu)$ at $w\nu$. This argument uses no extra linearity
assumption on the given second family.

For the intertwiner root bound we take the Weyl-conjugate character and use the
sectionwise root bound on the expansion with domain $D$. Equality on $D$ preserves
the local holomorphic numerators, roots and exponent. The Eisenstein root bound is
already the corresponding sectionwise assertion.
