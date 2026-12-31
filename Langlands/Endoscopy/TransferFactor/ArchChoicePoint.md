# Points of the cover and evaluation at the torus image

These are geometric and sign calculations for the archimedean product in
[ArchFactors](ArchFactors.md), following [ChoicePointNormalization](ChoicePointNormalization.md).
They use the convention of Langlands and Shelstad, *On the definition of
transfer factors* (1987), §§3.4 and 3.7.

For a maximal torus $T$ of $G$, `Arch.exists_coverPoints_mul_torusPoints`
writes any $g\in G(K)$ as $\pi(h)t$ with $h\in G_{\rm sc}(K)$ and
$t\in T(K)$. The separable closure $K$ is algebraically closed in
characteristic zero. Surjectivity of $G_{\rm der}\times T\to G$ and then
of the central isogeny $G_{\rm sc}\to G_{\rm der}$ gives the two lifts
by `exists_lift_of_surjective`. Both maps are locally of finite type.

For a quasi-split choice $c$, extension of the point `c.imageInG` to $K$
commutes with the inclusion of the torus. If the centralizer of the torus
point is contained in its torus, commutativity gives equality, so the
image is strongly regular. When $c$ is admissible at this image, the
identity conjugator gives the trivial cocycle for $\Delta_{III_1}$.
[Sign duality](ArchDualityProof.md) makes evaluation a homomorphism,
so this class evaluates to one. Uniqueness under the same centralizer
bound then gives `deltaIIIOne_imageInG_eq_one`. Removing this factor
from $\Delta_0$ yields `deltaZero_imageInG_eq`, the equality with the
four-term product `deltaQuasiSplitPart`.
