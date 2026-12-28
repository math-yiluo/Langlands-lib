# Normalizer volumes from matching measures

`SourceLevi.ChartComparison.ofTarget` constructs a
[chart comparison](NormalizerTransition.md) from alignment of the norm
charts, a transition character with the joint kernel and factor comparison
conditions, and the target volume comparisons. The source volume condition
on matching rows singular in the ambient group follows from these inputs
and the matching measure data.

This is a consequence of the local normalization for matching pairs in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.4 pp. 34–35, applied to the changes of coordinates of I.2.5–6 pp. 35–40
and the Levi comparison of I.4.12 p. 97
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## All matching Levi rows

`regularVolume_match` only requires norm alignment and target volume
comparisons in addition to the two local matchings and the normalizer.
Given a regular Levi point $q$ matching an auxiliary point $\varepsilon$
in the second chart, pull the projection of $\varepsilon$ back along the
target isomorphism and choose a rational auxiliary lift. Alignment carries
strong regularity back to the first chart, hence the lift is regular.
The inverse normalizer image $p$ of $q$ is regular in the Levi and belongs
to the matching locus of this lift by [ChartNorm](ChartNorm.md).

The map `regularNeutral` goes from the neutral centralizer of $q$ to that
of $p$. Its composite with the forward normalizer group map is the
inclusion, as `regularNeutral_inverse` verifies by identifying the chart
map for the inverse normalizer element. Now extract the two neutral maps
from matching measures and apply [NeutralMap.volume](MatchingVolume.md).
This proves `RegularVolume` for $q$ without testing ambient regularity.
The argument concerns matching rows and gives no additional volume
comparison at unmatched points.
