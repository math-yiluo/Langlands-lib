# Closed rational adjoint orbits of semisimple Lie elements

Let \(G\) be a smooth affine group of finite type over a complete
nontrivially normed field \(F\). Give \(\mathfrak g(F)\) its module
topology. If \(x\) is semisimple in the sense of
`GroupScheme.Lie.IsSemisimpleElement`, then its orbit under \(G(F)\)
is closed. This is `RationalLie.closed_orbit_semisimple`.
`closed_orbit_semisimple_local` uses the compatible complete norm
of a nonarchimedean local field. Neither result imposes a restriction
on the characteristic.

The proof uses a slice at a point of the **closure**. In particular,
it does not assume that the limit point is geometrically conjugate
to \(x\).

## The linear slice

For \(y\in\mathfrak g(F)\), `commutingVectors y` is the kernel \(H\)
of \(\operatorname{ad}(y)\). Suppose \(H\) intersects the image of
\(\operatorname{ad}(y)\) trivially. Rank and nullity give
\[
 \mathfrak g(F)=[\mathfrak g(F),y]+H.
\]
In `open_commutingVectors`, choose coordinates on \(H\) and on the Lie
algebra and let \(B\) represent the inclusion. Since \(y\in H\), it
has a parameter \(t_0\). The displayed sum gives exactly the
surjectivity condition for the map \((g,t)\mapsto\operatorname{Ad}(g)Bt\)
at \((1,t_0)\), by `Lie.adjointKernelDifferential_mulVec`. Apply
`OpenLieSlice.exists_open_slice` to the inverse image of an arbitrary
open neighborhood \(W\) of \(y\) under \(B\). Thus the rational
conjugates of \(H\cap W\) cover a neighborhood of \(y\).

## Separating conjugates in the slice

`closed_orbit_of_separable` only needs a matrix representation whose
differential \(D\) is injective and a separable polynomial \(p\)
annihilating \(D(x)\). The equation \(p(D(v))=0\) holds on the entire
rational orbit. Indeed, `aeval_smul_eq_zero` uses conjugation of the
tangent matrices and `SeparableSlice.difference` with the intertwining
matrix as its last argument, so the twisted commutator is zero.
By continuity the equation persists at every point \(y\) of the closure.

Apply `SeparableSlice.rigidity` at \(D(y)\). The double commutator
criterion, preservation of brackets by \(D\), and injectivity show
that \(H\) intersects the image of \(\operatorname{ad}(y)\) trivially.
The isolation assertion gives an open neighborhood \(W\) of \(y\)
such that for \(z\in H\cap W\), the equation \(p(D(z))=0\) forces
\(D(z)=D(y)\), hence \(z=y\). By the slice result some conjugate of
such a \(z\) belongs to the orbit of \(x\), since that orbit meets
every neighborhood of \(y\). Therefore \(z\) itself belongs to the
orbit, satisfies the equation and equals \(y\). This proves closedness.

Finally, `Lie.exists_injective_kernelDifferential` provides a
representation with injective differential. Semisimplicity of \(x\)
gives geometric semisimplicity of its tangent matrix. Thus
`SeparableSlice.separable_minpoly` supplies the required polynomial.
