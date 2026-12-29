# Pulling back the reduced mark to a branch

Let $D=\operatorname{Spec} k[[t]]$ be a coordinate disc on $X$ with origin
$c$. Fix a morphism $p\colon Z\to X$ and a lift
$m\colon\operatorname{Spec} B\to Z$ over the disc. The induced map
$e\colon\operatorname{Spec} B\to D\times_X Z$ is `branchInclusion`.
Suppose $e$ is a monomorphism and $j\colon\operatorname{Spec} k\to
\operatorname{Spec} B$ lies over $c$.

`branch_cartesian` identifies the pullback of $m$ along $m\circ j$ with
$\operatorname{Spec} k$, with projections $j$ and the identity. First,
`base_cartesian` uses the length-two truncation of the coordinate disc to
apply `FormalDisc.centre_cartesian`. Cancelling the square defining
$D\times_X Z$ from this pullback gives the pullback of the projection to
$Z$ along $m\circ j$, with projections $e\circ j$ and the identity. The
square for $e$ and $e\circ j$ is cartesian by monicity of $e$. Pasting
these two squares gives the claim.

`branchIdeal_maximal` assumes also that $p$ is separated, $j$ is a closed
immersion and $m\circ j$ has image the closed point $y$. Its composite with
$p$ is a $k$-point of $X$ over $k$, hence a closed immersion. Separatedness
of $p$ then makes $m\circ j$ a closed immersion. Since $\operatorname{Spec} k$
is reduced and its image is closed, `point_ker` identifies the kernel ideal
sheaf of $m\circ j$ with the vanishing ideal of $y$. By
`Multidegree.ker_comap` and the cartesian square, the pullback of this ideal
sheaf along $m$ is the kernel ideal sheaf of $j$. On global sections $j$
induces a surjection onto $k$. Transporting its maximal kernel to $B$ by
`Scheme.ΓSpecIso` proves the maximality of `branchIdeal`.
