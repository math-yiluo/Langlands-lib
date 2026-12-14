# Positivity from the total cochain space

This module combines the dimension criterion for positive representatives with the exterior pairing modified by the sign of argument reversal. The product of the relative cochain spaces in degrees zero through $m$ embeds by summing homogeneous families. The resulting families are horizontal and have Lie derivative weight zero. The componentwise inclusion of the product of the coboundary spaces is injective.

Write $C,B$ for these total cochain and boundary spaces. If the cochains are finite dimensional and degree $m+1$ has no cochains, summing the differential rank formula gives

$$
\dim C=2\dim B+\sum_{i=0}^m\dim H^i.
$$

The initial and terminal boundary spaces vanish. By descent of the exterior pairing in each pair of degrees, the reversed diagonal vanishes on $B$ and subtracting an element of $B$ from a homogeneous cocycle preserves the diagonal.

`ExteriorPairing.positive_of_total` assumes a positive dimension bound for the reversed real diagonal on $C$ at least as large as the total cohomology dimension. A positive subspace realizing this bound has codimension at most $\dim B$. The projection from $B$ to the quotient by that subspace is injective, hence surjective. Thus a homogeneous representative of a nonzero class can be moved into the positive subspace by subtracting a total boundary. In degree $q\le m$ this gives strict positivity on nonzero classes after multiplying the original pairing by the reversal sign in degree $q$ and taking the real part.
