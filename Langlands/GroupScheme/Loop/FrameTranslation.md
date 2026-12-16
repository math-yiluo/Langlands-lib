# Loop translation on framed torsors

Let $G$ be a group scheme over $k[[t]]$. At a commutative $k$-algebra
$A$ a point of `Grassmannian G A` is an isomorphism class of a $G$-torsor
on the disc together with a section on the punctured disc. Given a loop
$g\in G(A((t)))$, `Langlands.GroupScheme.Loop.Framed.reframe` keeps the
torsor and multiplies its chosen section on the left by $g$, viewed as a
section via the inverse of `loopEquiv`. Equivariance of a torsor
isomorphism makes the resulting `translate` well defined on classes.

`FrameTranslationStatement` asserts the identity and multiplication laws
for this left action and its compatibility with each algebra map $A\to B$.
When $G$ is flat and locally of finite presentation, translation carries
the image under `ofCoset` of $hG(A[[t]])$ to that of $ghG(A[[t]])$.
Finally, a loop over $k$ defines a natural endomorphism of the
Grassmannian by translating at every $A$ by the extended loop.

This is an internal construction for geometric local Picard components.
It makes translation available as a natural transformation, including
on test algebras where a framed torsor need not come from a loop coset.
