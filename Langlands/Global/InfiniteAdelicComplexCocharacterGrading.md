# Cocharacter eigenspaces of the complexified archimedean Lie algebra

Let \(G\) be affine over a number field \(F\), with its archimedean smooth
structure, and let \(\chi\colon\mathbb G_m\to G\) be a cocharacter.
`complexifiedCocharacterTangent` is the pure tensor \(1\otimes X_\chi\),
where `cocharacterTangentVector` realizes the tangent of \(\chi\) at the
identity in \(\operatorname{Lie}(G(F_\infty))\). For each \(n\in\mathbb Z\),
`eigenspace_ad_complexifiedCocharacterTangent` identifies the \(n\)-eigenspace
of its complex adjoint action with the complexification of the real
realization of the algebraic \(n\)-weight space.

On pure tensors, the complex adjoint action is the scalar extension of
\(\operatorname{ad}(X_\chi)\). For an integral eigenvalue, flat scalar
extension identifies the kernel of the adjoint action minus that scalar with
the complexification of the real kernel. The real eigenspace comparison is
`eigenspace_ad_cocharacterTangentVector` in
`Langlands.Global.InfiniteAdelicCocharacterGrading`.

Real realization and then scalar extension carry the sum of the algebraic
weight spaces to the whole complexified tangent space. An eigenspace for a
scalar outside the image of \(\mathbb Z\) is disjoint from this sum by
independence of the eigenspaces. The kernel and positive-eigenspace sum
therefore come from the zero weight space and the sum over weights
\(n+1\) for \(n\in\mathbb N\), respectively.

For a morphism of smooth affine groups, the image of the complexified
archimedean differential is the complexification of the real realization
of the algebraic differential's image. The proof applies `Lie.range_baseChange`
to the real tangent map and then uses `realizedTangentSubmodule_range`.
The differential takes a complexified cocharacter tangent to the tangent
of the composite cocharacter by naturality of `tangentVector` and
postcomposition on dual-number points.
Together these comparisons transport the algebraic Levi and radical weight
descriptions in `Langlands.GroupScheme.Rational.ParabolicLieGrading` to the
complexified archimedean Lie algebra.
