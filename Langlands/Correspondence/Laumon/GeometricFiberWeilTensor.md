# Tensor products and geometric-fibre descent of condensed sheaves

Let \(f:X\to\operatorname{Spec} k\) be a scheme over a finite field. Let \(P=p^*\)
be inverse image on pro-étale modules over the condensed coefficient ring
\(\Lambda\), where \(p:\bar X\to X\) is the geometric-fibre projection. Write
\(Q=(\mathrm{Fr}_{\bar X}^{-1})_*\) for direct image along the inverse of the
geometric Galois Frobenius. A Weil object in this model is a module \(M\) on
\(\bar X\) with an isomorphism \(QM\simeq M\). The descent functor
`geometricFiberWeilLowerStar` sends \(M\) on \(X\) to \(PM\) with the isomorphism
given by `geometricFiberProjLowerStarFrobeniusIso`.

In the namespace `AlgebraicGeometry.ProEtale.CondensedRing`,
`geometricGaloisFrobeniusLowerStarMonoidal` transports the strong monoidal
structure of \(\mathrm{Fr}_{\bar X}^*\) along `upperStarIsoLowerStarInv`.
`geometricFiberProjLowerStarFrobeniusIso_isMonoidal` proves that the invariance
isomorphism \(s:QP\simeq P\) is monoidal for this choice. It writes \(s\) as
the comparison \(QP\simeq \mathrm{Fr}_{\bar X}^*P\) followed by the pullback
composition and congruence isomorphisms for \(p\circ\mathrm{Fr}_{\bar X}=p\).
The composition comparison respects the unit and inverse tensorator by
`upperStarComp_hom_app_unit` and `upperStarComp_hom_app_tensor_δ`. The
congruence comparison is the identity after substituting the equality of
scheme morphisms.

For a fixed module \(L\) on \(X\), `tensorRightCompGeometricFiberWeilLowerStarIso`
is the natural isomorphism
\[
  \operatorname{Desc}(-\otimes L)\ \simeq\
  \operatorname{Desc}(-)\otimes \operatorname{Desc}(L).
\]
The right side is `IsoAlgebra.tensorWith` with the Frobenius isomorphism
\(s_L\) and the transported monoidal structure of \(Q\). Its underlying
isomorphism at \(M\) is the inverse tensorator
\(\delta_P:P(M\otimes L)\simeq PM\otimes PL\). Equivariance follows by
precomposing with the tensorator of \(QP\) and applying the tensor equation
for \(s\). Naturality follows from naturality of \(\delta_P\). The construction
works for any fixed module \(L\) in the underived condensed model.

The descent isomorphism and the inverse-image comparisons are those of
`WeilConjectures.WeilSheaf.CondensedModelWeil`,
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.CompMonoidal`,
and `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.UnitCoherence`.
The fixed-factor Weil tensor is from
`WeilConjectures.CategoryTheory.Endofunctor.StrictPairTensor`. These modules
are from the weil-conjectures dependency at commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`. The comparison follows from
coherence of inverse image and the definition of tensoring Weil objects.
