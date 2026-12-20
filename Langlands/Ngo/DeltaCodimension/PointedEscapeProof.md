# Codimension on opens of the pointed Hitchin base

`pointedEscape` proves `PointedEscapeStatement` using
`largeDegree` and `toralTwistCover`. This is the passage
from the estimate of Proposition 5.7.2 to the observation about bad
indices in §7.8.2 of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
as formulated in [PointedEscape](PointedEscape.md).

For each defect $d$, choose the degree threshold $N(d)$ in the estimate
on the generically regular base $U$. Given $b$, use the maximum of $N(d)$
over `Finset.range (b + 1)`. This threshold is independent of the line
bundle, the representing scheme, the mark and the open of the pointed
base. A degree strictly above it satisfies the strict degree inequality
for every $d \le b$.

The equality `coxeterBound_map` transfers good characteristic to the
transported base because the root datum isomorphism preserves root heights.
Hence the toral cover is flat by `toralTwistCover`. The instance
`twistedMap_flat` passes flatness to the line twist. The projection of the
pointed base to the locus regular at the mark is a base change of this
twisted cover by `pointed_toral_isPullback`. Composing with the inclusion
of that locus into $U$ and restricting the source to any open $V$ gives
a flat map $q \colon V \to U$.

The stratum `pointedAnisotropicDeltaStratum` at $d$ is by definition the
inverse image under $q$ of the level set of `deltaAtPoint` at $d$.
Thus `flatCodimension` carries the lower bound $d$ to its inverse image
for every $d \le b$. If the codimension on $V$ is strictly less than $d$,
then $d \le b$ is impossible, so $b < d$.
