# Two conjugation formulas

For a homomorphism \(u:\mathbb G_a\to G\) and an element \(c\) of a
test algebra \(A\), `Cameral.Wall.point` is \(u(c)\in G(A)\). It uses
`LocalSplitCell.rootPoint` with the global section corresponding to \(c\)
under the affine spectrum equivalence. The construction is natural in the
algebra by `map_point`. Its purpose here is to use the additive root
subgroup in the codimension-one extension argument of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 2.4.7.

`Cameral.Wall.conj_torus` and `Cameral.Wall.adjoint_point` are the group
and Lie algebra calculations used to extend the cameral comparison across
a root hyperplane. They follow from the character equivariance of an
additive root parametrization \(u\). The Lie calculation uses the same
dual-number method as `RootTranslationProof`, keeping the scalar explicit
over an arbitrary algebra.

On any test algebra the map \(c\mapsto u(c)\) is additive, and conjugation
by \(t\) sends \(u(c)\) to \(u(\alpha(t)c)\). Rearranging gives
\[
u(c)t u(c)^{-1} = u(c-\alpha(t)c)t .
\]
For the torus point over dual numbers representing \(\xi\), the character
has value \(1+\epsilon\,d\alpha(\xi)\). Substituting the constant lift of
\(c\) gives a root parameter \(-\epsilon\, d\alpha(\xi)c\).
`LocalSplitCell.smul_val_of_val` identifies this root point with a scalar
multiple of the extended tangent \(E\) of \(u\). Consequently
\(\mathrm{Ad}(u(c))\xi=\xi-d\alpha(\xi)cE\).
If \(d\alpha(\xi)c=-1\), `adjoint_point_of_mul` gives exactly \(\xi+E\).
