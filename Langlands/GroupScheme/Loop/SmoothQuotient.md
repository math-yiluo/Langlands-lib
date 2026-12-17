# Smooth local loop representatives

For a smooth affine group scheme $G$ over $k[[t]]$ and a $k$-algebra $A$, a point of `Grassmannian G A` is an isomorphism class of a $G$-torsor on the disc over $A$ with a frame on the punctured disc. `LocalLoopRepresentativesStatement` asserts that its pullback under some smooth surjection $\operatorname{Spec}B\to\operatorname{Spec}A$ belongs to the image of the loop cosets over $B$. This assertion holds for an arbitrary commutative base ring $k$.

`SmoothQuotientStatement` includes this assertion. In addition, suppose $k$ is an algebraically closed field, $H$ is smooth, and $i:H\to G$ is a homomorphism that becomes an isomorphism over $k((t))$. Let $p$ be a natural transformation on the framed torsor functors that acts on loop representatives by $i$, as expressed by `IsLoopMap`. Then $p$ has smooth local lifts on all affine tests, and the map on $k$-points is a quotient map for the geometric topologies of any two ind-scheme presentations.

This is the local trivialization argument for the passage to connected components in Ngô, §3.9. The cover comes from the restriction of the disc torsor to $t=0$.
