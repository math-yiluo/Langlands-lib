# From geometric Levi compatibility to common regular rows

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.3.3, p. 60 discusses induction of endoscopic data, the corresponding classes and the restriction of auxiliary transfer factors. The following formulation distinguishes the domains of these assertions in the nonarchimedean setting of I.4.11(i). It gives sufficient inputs to [the shared Levi comparison](LeviMatching.md). Fix a source embedding $L$ and a target embedding $U$ of twisted Levi spaces. These embeddings are part of the data throughout. Relevance of the datum is a separate condition.

## Forward comparison

`LeviMatching.Forward L U N n` asks that at every geometric torus parameter of the lower norm chart $n$, the two resulting points, included by $U$ and $L$, be related by the ambient chart $N$. By equivariance of the two geometric inclusions under twisted conjugation, this gives compatibility on the geometric semisimple classes described by the charts (`Forward.geometric`). The inclusions commute with scalar extension at rational points, yielding `Forward.rational`.

For an auxiliary Levi embedding $W$ with downstairs embedding $U$, `Forward.extends_iff` gives the exact domain of inclusion of a matching pair. Both the auxiliary lift and the source must be strongly regular after inclusion in the respective ambient spaces. Necessity follows from membership in the ambient pair set. For sufficiency use the projection square and the rational comparison. The resulting ambient source point itself witnesses strong regularity relative to the source. In particular a lower regular pair alone does not guarantee membership in the ambient pair set.

## Converse with fixed target

Work on a common row, with a fixed lift $\delta$ regular before and after inclusion and satisfying both norm charts' strong conditions. `NormData.GaloisStable` requires stability of the geometric norm relation over rational target points under Galois action on the source. Norm uniqueness then implies that the lower geometric source class is Galois invariant. Its image under $L$ matches the included target by the forward calculation. Norm uniqueness in the ambient group identifies that image up to conjugacy with a strongly regular point. Transporting the centralizer model gives `Forward.common` without choosing a rational source match.

`Forward.classes` identifies both loci with the rational parts of these geometric classes and applies [rational orbit descent](LeviClassDescent.md). Thus an ambient rational match $y$ admits $g\in G(F)$ with $g^{-1}y\theta(g)$ in the included lower matching class (`Forward.back`, with $\theta$ denoting the source twist). The target stays fixed. For $y$ already in the twisted Levi and elliptic there, [elliptic containment](EllipticContainment.md) puts this conjugator in the rational normalizer of the twisted Levi (`Forward.back_elliptic`). The general comparison uses rational ambient conjugacy. It makes no identification of a whole nonelliptic fiber under the Levi normalizer.

## Restriction of factors

`Forward.compatible` assembles `LeviMatching.Compatible` from the common geometric calculation, equality of the twist determinants and the [Levi bifactor criterion](LeviBifactor.md), taken as a hypothesis. Its relation `ExtendsPair` uses pairs in the two strong domains for the specified embeddings. Root restriction and the adjoint comparison of pairing terms are only required on this relation. When it is nonempty an agreement at one related pair fixes the normalization. This supplies the inputs to `Compatible.agree` and `Compatible.restricts` separately for each occurrence of the Levi.
