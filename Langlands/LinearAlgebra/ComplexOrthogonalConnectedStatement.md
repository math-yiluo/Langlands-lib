# Components of a complex orthogonal group

Let \(V\) be a finite-dimensional normed complex vector space and \(Q\) a
quadratic form with nondegenerate polar bilinear form.
`ComplexOrthogonalConnectedStatement` states that the identity component
of the group of linear isometries of \(Q\) is exactly its determinant-one
subgroup. `actions` and `properActions` realize the two groups as sets of
maps \(V\to V\) with the topology of pointwise convergence. This choice
makes both point evaluation and restriction to a fixed subspace continuous.
The statement includes the zero space.

This is a derived topological consequence of the reflection generation
in `Langlands.LinearAlgebra.QuadraticReflectionGeneration`. One application
is to each eigenspace of a twisted sign in the complex orthogonal group
in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1](https://arxiv.org/abs/2410.13504v3).
Here the topology is the ordinary complex topology. The statement makes
no assertion over other fields or for a group scheme.

The module proves two ingredients. First, `preconnected_reflections`
works even for a degenerate form. Given two normals \(x,y\) of nonzero
value, put \(d=y-x\) and \(w(t)=x+td\). With \(B\) the polarization,
\[
 Q(w(t))=Q(x)+t^2Q(d)+t B(x,d).
\]
This polynomial is nonzero at zero, so it vanishes at only finitely many
complex numbers. The complement of this exceptional set is connected by
`Set.Countable.isConnected_compl_of_one_lt_rank`. On it the reflection
\(v\mapsto v-B(v,w(t))w(t)/Q(w(t))\) is continuous in the parameter at
every fixed vector. Its image contains both prescribed reflections.
Second, `det_sign_of_isometry` applies `exists_reflectionWord` and
`det_reflectionWord` to reduce the two possible determinants to the
parity of the number of reflections.

The component equality is left as a proposition. Its mathematical basis
is that a product of two reflections can be joined to the identity by
varying one normal while fixing the other. Repeating this with an even
word gives the inclusion of the proper group. In the other direction,
the determinant is continuous by evaluation on a basis and is constant
on every connected set of isometries.
