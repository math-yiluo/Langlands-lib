# Adjoint localization for descent

`Langlands.Stabilization.Descent.AdjointLocalization` derives the arithmetic
implication in `DescentCentralLiftStatement` for adjoint groups over number
fields, with the standard embeddings at finite and real places. It works in
universe zero. The input `x` is a class of locally constant cocycles with
values in the geometric points of the group scheme `A`.

For an extension field `L` and an embedding of algebraic closures over the
base field, `localize` uses `DescentInclusion.restrictClass` along the
decomposition homomorphism and extension of points. The defining equation
of that homomorphism gives equivariance by functoriality of extension.
The theorem `localize_neutral_iff` compares the cohomology conventions
on a representative `z`. Writing `t` for the extended value of `z` on the
restriction of `σ`, the condition in the orbit quotient is
\(1=a^{-1}t\,\sigma(a)\) for a single local point \(a\) and every
\(\sigma\). This is equivalent to \(t=a\,\sigma(a)^{-1}\), the condition
in `NumberFieldHasseKernel.IsLocallyTrivialAt`.

The set `kernel A` consists of classes neutral at all finite and real
places. By applying the comparison to one locally constant representative
at every place, `mem_kernel_iff` identifies membership with membership of
the underlying class in `NumberFieldHasseKernel.GaloisKernel A`.
For smooth affine `A`, `hasseEquiv` uses `numberFieldHasseKernelGalois`
to identify this set with `NumberFieldHasseKernel F A`. If `A` is adjoint,
`TwistedElliptic.hasse_of_adjoint` makes this last type a subsingleton.
Comparing with the everywhere trivial cocycle proves `adjoint`. This
argument only detects the neutral class and does not assert injectivity on
arbitrary pairs of global classes.
