# Descent of strong regularity along a Levi embedding

For the fixed embeddings in [LeviForward](LeviForward.md), the lower strong norm condition in the common-row converse follows from the ambient condition. This sharpens the geometric comparison used in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.1.8, pp. 11–12 and I.3.3, p. 60. Write $L$ and $U$ for the twisted source and target embeddings, and $n$ and $N$ for the Levi and ambient norm charts. Assume `LeviMatching.Forward L U N n`.

## The geometric source point

`NormChart.targetIdentity` uses the target pinning on both sides, with the same central origin, identity pinned automorphism and identity torus map. Apply the [Borel pair calculation](NormParameters.md) to this chart at a semisimple target $\delta$ and lift its geometric torus parameter along the surjective torus map of $n$. This gives `NormData.target_parameter`, a geometric source point $y=te$ on the pinned coset matching $\delta$. Its [semisimplicity](NormCocharacter.md) follows from the pinned action. At this stage the point need not be rational or strongly regular.

If $U(\delta)$ is strong for $N$, then $L(y)$ is strongly regular. Indeed, forward compatibility and uniqueness of the geometric source class put it in the class of the ambient regular witness. Transport the regular model by a conjugator.

## The full centralizer

`LeviCoordinates.geometricSquare` intertwines the adjoint actions at $y$ and $L(y)$ over the algebraic closure. The [defining cocharacter](TowerSeparation.md) of the Levi still has centralizer the Levi after scalar extension. It is fixed by the ambient adjoint at the origin and commutes with the Levi component of $L(y)$. It therefore factors through the twisted centralizer at $L(y)$. As this full group is commutative, it centralizes the cocharacter, so it lies in the Levi. Factoring its inclusion through the closed Levi embedding and using the intertwining square gives the full twisted centralizer at $y$ with the same neutral torus (`geometricRegular`). This argument retains disconnected components.

Thus `Forward.regular_source` gives a representative regular on both sides, and `Forward.strong` gives the lower strong condition. For auxiliary points `Forward.lower` applies this to the [semisimple projection](AuxiliaryProjectionSemisimple.md) and uses compatibility of projection with the embeddings.

## Rational converse

Over a characteristic-zero nonarchimedean local field, assume also `n.GaloisStable`. Given a regular rational ambient source match of $U(\delta)$, the class of $y$ is Galois invariant by norm uniqueness. The ambient match belongs to the rational fiber of $L(y)$. [Rational Levi descent](LeviClassDescent.md) supplies a regular rational representative in the class of $y$ and a rational ambient conjugator carrying the given match to its image. Compose the geometric Levi conjugator with the original source transporter to obtain the match with the same $\delta$ (`Forward.conjugate`). For a source point already in the twisted Levi and elliptic there, `Forward.conjugate_elliptic` gives a conjugator in the [rational normalizer](EllipticContainment.md). No general normalizer assertion or implication concerning relevance is used.
