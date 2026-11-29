# The condensed coefficient comparison for Weil tensor products

Let \(X\) be a scheme over a finite field \(k\), and let \(\ell\) be a prime
different from the characteristic of \(k\). The functor
`ProEtaleWeilSheaf.toCondensed` transports the geometric-fibre module and its
Weil isomorphism from the native \(\overline{\mathbf Q}_\ell\)-adic model to
condensed modules. Write \(E\) for the equivalence on the underlying modules,
\(F\) for inverse Frobenius direct image in the native model and \(Q\) for
inverse Frobenius direct image in the condensed model. The transport uses
the comparison \(QE\simeq EF\).

`ProEtale.CondensedRing.ModuleLowerStarTensorProjection` is the projection
equation for a specified lax monoidal structure on module direct image.
For modules \(M,N\) the tensorator after the projection onto the relative
tensor of the direct images is the ordinary direct-image tensorator followed
by direct image of the relative tensor projection of \(M,N\).

`ProEtaleWeilSheaf.tensorFunctorCompToCondensedIsoOfTensorator` takes a
strong monoidal structure on \(Q\) satisfying this equation. For a fixed
native Weil sheaf \(L\), it gives the natural isomorphism
\[
  \operatorname{toCondensed}(-\otimes L)\ \simeq\
    \operatorname{toCondensed}(-)\otimes \operatorname{toCondensed}(L).
\]
The source tensors by `tensorFunctor` and the target by `IsoAlgebra.tensorWith`,
using the supplied monoidal structure. The fixed factor is on the right in
both models.

On underlying modules the isomorphism is `condensedRelativeTensorIso`.
To check its inverse against the Weil structures, the proof first compares
the ordinary direct-image tensor maps. It precomposes with the projection
to the relative tensor, uses the supplied projection equation and the fact
that `adicLowerStarCompCondensedModIso` is the identity on underlying
abelian sheaves, and applies `lowerStarForgetAb_tensor`. The formula
`Mod.μ_map_tensorπ_comp_tensorLeftCompMapModComapIso_hom` then identifies
the composite with the projection in the native model. Naturality in the
two factors lets this square be followed by the two Frobenius structure
maps. Cancelling the condensed tensorator gives the strict-pair morphism
equation. Naturality with the second factor fixed gives the asserted
natural isomorphism.

The coefficient comparison and projection equation used in this calculation
are in `WeilConjectures.WeilSheaf.Native.Projection.AdicSheafTensorSquare`.
The native tensor and the strict-pair tensor are in
`WeilConjectures.WeilSheaf.Dual` and
`WeilConjectures.CategoryTheory.Endofunctor.StrictPairTensor`, respectively.
These modules are from the weil-conjectures dependency at commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
