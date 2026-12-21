# Chevalley ranks when forgetting a frame

`FramingRankStatement` is a general dimension lemma motivated by Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.5.6 and 4.9.3 (the latter on pp. 69–70). Passing to a rigidified presentation introduces degrees of freedom in choosing a trivialization. For a comparison of smooth commutative group schemes one can express the correction in terms of the actual forgetful morphism.

Over an algebraically closed field, let $f:F\to P$ be a homomorphism between smooth commutative group schemes. Assume that the underlying morphism is affine and smooth of relative dimension $r$. If the Chevalley ranks of $F$ and $P$ are $(b,s)$ and $(a,d)$ respectively, then

$$b=a,\qquad s=r+d.$$

Here the first rank is the abelian rank and the second the affine rank. The idea is to restrict $f$ to identity components and compose it with the abelian quotient of $P^0$. The new kernel is affine, and its dimension is obtained by adding $r$ to the dimension of the old kernel.

This is a derived criterion. To use it for a group representing framed torsors, one must construct the homomorphism to the group representing the sheaf of unframed classes, verify affineness and smoothness, and determine $r$. In particular the action of global automorphisms on choices of frame matters. The statement does not equate $r$ with the dimension of a framing group without those checks.
