# Restriction of local characters to a torus

Let $i:T\to G$ be an $F$-homomorphism from a torus to a quasi-split group
over a nonarchimedean local field. Fix a separable closure. In the character
module model the map from the fixed complex dual centre to the fixed dual
torus is precomposition with

$$
X_*(T)\longrightarrow \pi_1(T)\xrightarrow{\pi_1(i)} \pi_1(G).
$$

`torusFundamentalMap` is this equivariant integral map and
`fixedCentreRestriction` is the resulting map of fixed points. The more
general `fixedDualPullback` allows arbitrary integral modules.

`TorusRestrictionStatement` includes the torus and reductive dualities at
these groups. It asserts continuity of the restriction and injectivity on
fixed points when $i$ exhibits a maximal torus. It specifies a unique
homomorphism $p$ on components taking the component of each fixed central
point to the component of its restriction. The map $i_*$ on local cohomology
is multiplicative for the group law transported by the reductive invariant.
For the normalized dualities $e_T,e_G$, the assertion is

$$
e_T(p(c))(x)=e_G(c)(i_*x).
$$

There is no injectivity assertion for $p$. For a regular centralizer torus
and its inclusion, the formula gives the dual arrow in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §1.6.4, p. 16, in the intrinsic
character module model. The identification with coordinates from a chosen
cameral lift is separate.

`TorusRestrictionReductionStatement` assumes both local duality statements,
the torus comparison and the normalized natural injection. Precomposition
pulls evaluation coordinates back to evaluation coordinates. For a maximal
torus the character module map is the quotient projection followed by a
change of presentation, so it is surjective. Naturality on torsion
coinvariants gives the displayed identity by evaluation. This adapts the
maximal torus diagram in Kottwitz, *Stable trace formula. Elliptic singular
terms* (1986), Theorem 1.2, p. 368, using explicit hypotheses that cover
positive characteristic and general morphisms from tori.
