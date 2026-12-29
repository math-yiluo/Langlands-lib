# Amplitude and weak support in a fixed character

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 7.2.3
(p. 114), uses the same character on the perverse cohomology and on
ordinary cohomology in degree $2d$. `CharacterRowEstimateStatement` is a
conditional reduction of this assertion. It combines the passage from
freeness to amplitude after Proposition 7.4.10 (p. 121) with the argument
following Proposition 7.3.2 (p. 116).

Let $S$ be an irreducible, topologically Noetherian, separated scheme of
finite type and dimension $s$ over a separably closed field satisfying
`IsFiniteOrGeometric`, of positive characteristic different from $\ell$.
Fix the middle perverse cut and a bounded constructible complex $A$.
Assume that each simple quotient of a subobject in each perverse degree
has both maps split, that the perverse truncation connecting maps in
`VanishingSteps` vanish, and that ordinary cohomology vanishes above $2d$.
Suppose a family of endomorphisms of $A$ induces the given finite abelian
group actions on all perverse degrees and on ordinary degree $2d$. Require
equivariant isomorphisms reflecting perverse degrees about $s+d$.

For each character $\kappa$ one may choose a single retract $C$ realizing
these character pieces. It inherits `VanishingSteps` and satisfies the
criterion `FreeCharacterStalks` for restricting commuting free exterior
actions. Choose any subset $W$ of the base and any defect relation $D$.
For each support $Z$ occurring in $C$ and meeting $W$, require
`FreeSupportAction` in dimension $\dim Z$ for every minimum $\delta$ of
$D$ on **all** of $Z$. This includes a nonzero free module over
$\bigwedge V$ with $\dim V=2(d-\delta)$, using truncated subtraction of
natural numbers. At one point of $Z$, the ordinary degree $-\dim Z$
stalks of summands in perverse degree $n$ identify with subspaces $G_n$
that span this module and satisfy $V\cdot G_n\subseteq G_{n-1}$.
Ngô's direct sum grading supplies such subspaces. The amplitude argument
uses only spanning and the lowering rule, so the $G_n$ may overlap.

`CharacterRowBounds` asserts that for each simple subquotient of any
perverse $\kappa$-piece with support $Z$ meeting $W$ and each such minimum,

$$
\operatorname{amp}_C(Z)\ge 2(d-\delta),\qquad
\operatorname{codim}_S Z\le \delta .
$$

Here amplitude uses the perverse occurrence degrees of $Z$ in $C$, and
the inequality uses integer subtraction. In case of equality in the
codimension bound, on some ambient open meeting $Z$ the ordinary
$\kappa$-piece in degree $2d$ has a nonzero direct factor supported exactly
on the intersection, a closed pushforward of a nonzero locally free sheaf.
This applies to every realization of both character pieces. The statement
assumes neither a global codimension bound on the defect strata nor the
existence of a minimum for an arbitrary relation. Constructing the actions,
equivariant reflection and free modules for the geometric direct image is
separate from this implication.
