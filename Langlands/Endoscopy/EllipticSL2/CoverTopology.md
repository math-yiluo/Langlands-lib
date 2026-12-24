# The topology of the elliptic root cover

Let $F$ be a nontrivially normed field with proper metric and characteristic zero, $E=F[\eta]$ with $\eta^2=d$ nonsquare, and $T=E^1$. Assume `LocalClasses d` for the quadratic norm quotient. Give $T$ the matrix topology and $E^\times$ the unit topology from its finite-dimensional algebra. The [root cover](RootCover.md) has the subspace topology in
\[
 T\times (E^\times/N_{E/F}E^\times),
\]
where the norm subgroup is embedded as scalars and the second factor has the quotient topology. This is the pullback in Kaletha, *On L-embeddings and double covers of tori over local fields*, Definition 3.1.1 and Remark 3.1.3, applied to the torus of his *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37.

`rootSplitHomeomorph` upgrades `rootSplit` to a homeomorphism with $T\times\{\pm1\}$. In fact $z\mapsto(z,[z])$ is continuous by [the continuity of the inclusion into the quadratic units](ExtensionTopology.md). The inverse of the splitting multiplies this section by a function of the discrete sign alone. It is therefore continuous. Its source is compact and the target is Hausdorff since the scalar norms form a closed subgroup. This proves continuity in the other direction and compactness of the cover.

The sign `liftSign` is locally constant by the second projection. Thus the [genuine lift](Genuine.md) of $f$ is continuous exactly when $f$ is continuous, and locally constant exactly when $f$ is locally constant. Multiplication by the sign proves preservation and restriction along the section proves reflection. These deductions use no choice of auxiliary character.
