# Left quotients of continuous open homomorphisms

Let \(f:G\to D\) be a continuous open homomorphism of topological groups and let
\(\Delta\) be a subgroup of \(D\). If the image of \(f\) meets every left coset
\(\Delta y\), then `leftQuotientHomeomorphOfOpenHom` identifies
\(f^{-1}(\Delta)\backslash G\) with \(\Delta\backslash D\), by the map induced by
\(f\). The identity
\(f(yx^{-1})=f(y)f(x)^{-1}\) identifies the two coset relations. The left quotient
projections are open, so the resulting continuous bijection is open as well.

For a continuous homomorphism \(f\) and discrete \(\Delta\), the map
\(\ker f\hookrightarrow f^{-1}(\Delta)\) is an open embedding
(`isOpenEmbedding_kerInComap`). Its range is the preimage of the open singleton
\(\{1\}\) under the restriction into \(\Delta\).
Put \(H=f^{-1}(\Delta)\). If every value in \(f(H)\) has a lift in a subgroup
\(\Gamma\) of \(G\), then each \((\Gamma\cap H)\)-coset in \(H\) meets the kernel.
For \(y\in H\), a lift \(z\in\Gamma\) of \(f(y)\) has \(z^{-1}y\in\ker f\).
Applying the open homomorphism result to the kernel inclusion gives
`leftQuotientKerHomeomorph`, identifying \((\Gamma\cap\ker f)\backslash\ker f\)
with \((\Gamma\cap H)\backslash H\). These comparisons use the existing
coset carriers and quotient topology of `Langlands.Group.LeftQuotient`.
