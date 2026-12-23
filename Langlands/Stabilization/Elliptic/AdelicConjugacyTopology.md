# Open conjugacy classes on a closed adelic orbit

Write $A=\mathbb A_F$ for the adeles of a number field. For an affine group scheme $G$ of finite type over $F$ and a closed immersion $i:O\hookrightarrow G$, consider the projection

$$
 \pi:P\longrightarrow O\times O,\qquad
 P=(O\times O)\times_{G\times G}(G\times G),
$$

where the two maps into $G\times G$ are $i\times i$ and $(x,k)\mapsto(x,kxk^{-1})$. Assume that $\pi$ is smooth and surjective with geometrically connected fibres.

`mem_projection_iff` uses the pullback universal property on any test scheme. A lift of $(x,y)$ extracts a conjugator sending $i(x)$ to $i(y)$. Conversely a conjugator $k$ gives a lift using $(i(x),k)$. Thus the image of $\pi$ on adelic points is the conjugacy relation for these images in $G(A)$.

`adelic_open` derives the open mapping property for morphisms of affine schemes satisfying the same hypotheses as $\pi$. It chooses spreads by `numberFieldSpreadExistence`, applies the smooth open mapping assertion of `adelicSpreadSmoothOpen` (Conrad's Theorem 4.5) and uses `numberFieldSpreadAffineTopology` to rewrite both topologies in terms of affine points. In `open_relation`, affineness of the products and the pullback gives affineness of $P$, and finite type follows from the closed immersion, products and smooth projection. Hence the image of $P(A)$ is open in $(O\times O)(A)$.

For fixed $y\in O(A)$ the map $x\mapsto (x,y)$ into $(O\times O)(A)$ is continuous by `continuous_affineSchemePointPair`. Pulling the open relation back by this map proves that each fibre of $x\mapsto [i(x)]$ is open. This proves `locallyConstant`.

Finally, the adele ring is Hausdorff, so `isClosedEmbedding_affineSchemePointMap` gives a closed embedding on affine points. `affinePointsRingPointHomeomorph` compares the topology on the group of adelic points with this affine point topology by the identity on points. In `closed_range` the homeomorphism of $O(A)$ with the resulting closed range transports local constancy to that range.
