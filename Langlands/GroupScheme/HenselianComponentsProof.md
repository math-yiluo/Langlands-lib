# Proof of the reduction formula for components

`Langlands.GroupScheme.henselianComponents` proves `HenselianComponentsStatement`.
Let $R$ be a Henselian local ring with a surjection onto an algebraically closed
field $K$. Let $G$ be a smooth affine group scheme over $R$, let $i:H\to G$
be its relative identity component, and write $S=G_K$.

## Lifting and surjectivity

In `baseChangeSectionHom_surjective_of_henselian`, regard a rational point of
$S$ as a map to $G$ over the residue morphism. The smooth section theorem
`HenselianSections.exists_section_of_smooth_of_surjective` lifts this map to
an integral section. Its base change recovers the given point by the pullback
correspondence. This lifting step works for any field quotient of $R$.

Composing reduction with the surjective `rationalComponentProjection` gives a
surjection $G(R)\to S(K)/S^\circ(K)$. The quotient is finite by
`finite_rationalComponentQuotient`. Since $K$ is algebraically closed,
`rationalComponentEmbedding_bijective_of_isAlgClosed` identifies its underlying
set with the connected components of the scheme $S$.

## Kernel

`reductionComponent_ker` proves the equality of subgroups of $G(R)$

$$
\ker\bigl(G(R)\longrightarrow S(K)/S^\circ(K)\bigr)
= \operatorname{im}\bigl(H(R)\xrightarrow{i}G(R)\bigr).
$$

By `smoothBaseChange` and `range_eq_connectedComponent`, the image of $i_K$
is the connected component of the identity. The kernel criterion for the
rational component projection therefore asks whether the reduced section
lands in the image of $i_K$. This image is the inverse image of the original
open subset under $S\to G$. The projection of a base-changed section is the
restriction of the section, and the unique point of $\operatorname{Spec} K$
maps to the closed point of $\operatorname{Spec} R$. Thus the criterion is
membership of the section's value at the closed point in the image of $i$.

Every point of $\operatorname{Spec} R$ specializes to the closed point, so
membership there forces the entire image of the section to lie in this open
set. `FiniteEtaleImage.liftOver` then factors the section through $i$. The
converse follows by evaluating a factorization at the closed point. This
argument only needs locality of $R$ and surjectivity of $R\to K$ in addition
to the group scheme hypotheses.

## Connected field fibres

For any field $F$ over $R$, the same base change and image theorems identify
the image of $i_F$ with the identity component of $G_F$. If $G_F$ is connected,
$i_F$ is a surjective open immersion and hence an isomorphism of schemes.
`IsRelativeIdentityComponent.isIso_field` lifts this isomorphism first to
schemes over $F$ and then to group schemes. No surjectivity assumption on
$R\to F$ is needed.
