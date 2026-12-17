# Picard component sheaves on the pointed parameter scheme

`Langlands.Ngo.Hitchin.pointedPicardSheaves` proves
[`PointedPicardSheavesStatement`](PointedPicardSheaves.md) using
[`cocharacterInterpolation`](CocharacterInterpolationProof.md) and
[`picardModification`](PicardModificationProof.md).
This is the passage from the geometric formulas of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 4.10.3, p. 72, to the relative
quotients of §§5.5.1–4, pp. 98–99. The individual cocharacter maps, their
modification formulas and the descriptions of their dual images are given.

## From dual images to relations

At a geometric point $t$ let $(I,W)$ be its label. For either model write
$q_t:N\to C_t$ for the given map to the geometric component group.
`presents_of_dual_image` retains surjectivity from `HasDualImage` and uses
`cocharacterRelations` to compute
$$
\ker q_t=\bigcap_{\chi:C_t\to K^\times}\ker(\chi\circ q_t).
$$
For the neutral model, the image in the character group of $N$ consists of
all $W$-fixed characters. By the neutral part of `cocharacterRelations`
their common kernel is $\ker(N\to N_W)$. For the full model, the extra
condition is $I\leq W_0(\kappa)$ on the pulled-back character $\kappa$.
The common kernel is then `componentRelations` by definition.

## Realizing both quotients

Write $c$ for the tautological parameter over the pointed scheme $S$.
The group $H=c^*J$ is affine over the curve family by base change. It serves
as the ambient group in both applications of `describedBy_of_interpolation`.
The full model uses the identity of $H$. For the neutral model the open
immersion $J'\to J$ supplied by `IsRelativeIdentityComponent` pulls back
to an open immersion $c^*J'\to H$. This step requires no global affineness
of $J'$.

Apply `cocharacterInterpolation` separately to each chart and its geometric
modification formula. For each model the resulting square and transitions
satisfy `GivesGeometricClasses`. The first conclusion of `picardModification`
yields a torsor on the entire curve family for each $\nu\in N$.
Its restriction to every étale test has value $q_t(\nu)$ at every lift of
$t$. For the second conclusion use the model's connectedness at the mark
and rigidified representation, the pointwise presentation above and
openness of relations from `componentSheaves`. This gives `Realizes`.
The stalk identifications preserve the projected cocharacters, and germs
identify sections with precisely the assignments realized étale locally
by torsor families.

`componentSheaves` also supplies the epimorphic lattice projections,
the stalk presentations, the common relations on small étale tests,
the constant inverse images along maps of constant label and finiteness
of the stalks where $N^W=0$. Its last conclusion gives the unique
epimorphism from the neutral quotient to the full quotient commuting
with the projections. Comparison with extension of structure group on
torsors is a separate assertion.
