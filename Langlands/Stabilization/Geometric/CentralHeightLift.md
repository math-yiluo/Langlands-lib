# Compact representatives inside a height fibre

Arthur, *A stable trace formula III. Proof of the main theorems*, pp. 39–40, (3.10)–(3.12′), describes the support of the almost compact representatives on a fibre of total Levi height. This module sharpens the central support bound from `LeviDomainSupport` for the full product of local components. Write $W$ for the chosen central torus of a Levi $M$ and $H$ for its height on one component of $M_V$. Assume that $V$ contains all infinite places.

`GlobalCentralTorus.HeightLift` is a continuous map $s$ from the real character dual of the component into the image of $W_V$, satisfying $H(s(a))=a$ on the central directions. The proof of `heightLift_nonempty` constructs it as follows.

1. Restriction of adelic points to the specified local models is continuous. Each local comparison is a continuous bijective homomorphism. Its inverse is continuous by the open mapping theorem, using local compactness and second countability of the source and the Baire property of the target.
2. Restriction of an adelic point in the central torus lands in the image of $W_V$. This uses the surjection on points from the local torus model and compatibility of the embeddings with localization.
3. The central embedding induces an injection on real character duals. Choose a linear left inverse, continuous by finite dimensionality. Compose it with the positive adelic logarithm section of the torus, the central embedding and restriction. The section is trivial at finite places. Inserting the restricted points back into the adeles therefore recovers the original embedded point. The insertion identity and functoriality of character logarithms prove the asserted height identity.

`HeightLift.support` changes a compact containment modulo the torus to one modulo `heightKernel`, the intersection of its image with $\ker H$. If $x=zy$ with $z$ in the torus image, put $b=s(H(x)-H(y))$. Then
$$
x=(zb^{-1})(by),\qquad H(zb^{-1})=0,\qquad H(by)=H(x).
$$
When $H(x)$ and $y$ range over compact sets, the corrected representatives $by$ lie in a compact set by continuity.

`SupportedProducts.heightKernelSupport` applies this to products satisfying the local support bounds of `GlobalLeviEmbedding.SupportedProducts`, with compatible central tori on the Levi and the ambient group. Compact sets of heights have compact image under projection modulo the central directions. `SupportedProducts.compact_fibre` intersects the resulting compact set of representatives with the closed fibre. Its translates by the height kernel cover the topological support there. For compact height kernel the support on the fibre is compact by `heightSupport_fibre_compact`. With a noncompact central height kernel, compactness here is modulo that kernel, as required for a nonzero equivariant function by `compact_of_equivariant_fibre`.
