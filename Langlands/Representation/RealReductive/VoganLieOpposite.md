# Constructing the opposite-root flag

Let $S$ be a `SymmetricWeightBasis` with a finite right block, and let
`GradingChamber` relate the regular direction $Y$ to the grading $X$ on
the smaller algebra. `removalOrder` lists the right indices with
$\operatorname{Re}(w_i(X))<0$ in weakly decreasing order of height
$h_i=\operatorname{Re}(w_i(Y))$. The theorem `oppositeFlag` constructs an
`OppositeFlag` with the associated weights in reverse order. Sorting
indices preserves the multiplicity of every weight.

Write $d_k$ for the $k$-th right coordinate and $p$ for the projection to
the smaller Cartan. For $x,z$ in `negativeAlgebra` with all right
coordinates above height $h_k$ zero, `triangular` verifies the identity

$$
d_k([x,z])=w_k(p(x))d_k(z)-w_k(p(z))d_k(x).
$$

Indeed both inputs lie in the span of the nonpositive left vectors for
$Y$ and right vectors of height at most $h_k$. Bilinearity reduces the
identity to pairs of basis vectors. A bracket within either block lies
in the smaller algebra and has zero right coordinates. In the mixed
case a strictly negative left weight would force a contributing right
input to have height strictly greater than $h_k$ by weight addition. A
left weight with real part zero at $Y$ is zero by regularity, so the
left input comes from the Cartan and the identity follows from its
diagonal action on coordinates.

The remaining triangular conditions follow from duality of coordinates
and the vanishing of $p$ on the right block and on brackets in the
algebra. `TriangularCoordinates.flag` gives a flag from the joint kernel.
This kernel contains the smaller Cartan and opposite roots, and
`split_of_zero` gives the reverse inclusion. The negative eigenspace
condition follows from `negative_mem`.

This construction combines `VoganLieNegative` and `VoganLieTriangular`
to supply the flag required in `VoganLieDescent`.
