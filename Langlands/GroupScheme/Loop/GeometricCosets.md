# Geometric loop cosets and the affine Grassmannian

Let $K$ be algebraically closed and $G$ a smooth affine group scheme over
$K[[t]]$. Fix an ind-scheme presentation $P$ of the functor of isomorphism
classes of framed torsors. Give its $K$-points the final topology from the
stages of $P$. The topology `cosetTopology G P` on
$G(K((t)))/G(K[[t]])$ is induced by `ofCoset`, which frames the trivial
torsor using a representative. This definition makes sense for flat groups
locally of finite presentation as well.

`GeometricCosetsStatement` says that `ofCoset` is a homeomorphism and that
each loop translates the Grassmannian continuously. When the stages are of
finite type, each connected component of the coset space is open. For a
commutative $G$, `loopCommGroup` provides the commutative group of loops.
Multiplication on cosets is separately continuous, and there is a unique
bijection from the component group of the cosets to the set of connected
components of the Grassmannian carrying the component of each coset to the
component of its image.

This is a consequence of the field point comparison, the natural action on
frames, and the geometric topology on ind-scheme presentations. It allows
component calculations for the local Picard functor to use integral loop
cosets while retaining the topology of the geometric functor.
