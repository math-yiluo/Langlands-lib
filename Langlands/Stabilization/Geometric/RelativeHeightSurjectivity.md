# Surjectivity on relative heights

`RelativeHeightSurjectivity` concerns the canonical projection used in
Arthur, *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), §2, pp. 23–25. For a Levi inclusion
$M\to G$ the relative space is the kernel of the projection from
$\mathfrak a_M$ to $\mathfrak a_G$. The projection to global heights
must map the *local kernel* onto this kernel to justify the alternative
on p. 25.

The first assertion generalizes this surjectivity to an arbitrary
homomorphism $i\colon M\to G$ of connected reductive groups over a
field $F$ and an arbitrary extension $K/F$ in the same universe. With
`relativeHeight` and `projectRelative` as in
`Langlands.Stabilization.Geometric.RelativePlaces`, every real additive
functional on $X^*(M)_F$ vanishing on the restrictions from $G$
should lift to such a functional over $K$. The generality is motivated
by restriction to the split component of $M$. Its image in $G$ is a
split torus and the derived and central directions of a maximal split
torus of $G$ control restrictions of characters to that image.

The second assertion specializes to number fields and their completions.
If $v$ is a finite place in $V$ outside `geometricPlaces V i`, it gives
a nonzero local relative height that projects to zero. The statement
concerns single connected groups and does not assert descent of any
distribution or comparison of components.
