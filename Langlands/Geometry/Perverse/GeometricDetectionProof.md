# Joint detection by geometric fibres

Let $X$ be a scheme with noetherian underlying space and let $\ell$ be any
prime. The theorem `geometricDetection` proves [the four detection
criteria](GeometricDetection.md) for the condensed $\overline{\mathbf Q}_\ell$
coefficients of [the middle bounds](Basic.md). The tests use one algebraic
closure of $\kappa(x)$ at each scheme point $x$. For complexes they apply to
ordinary cohomology in every integer degree.

The proof combines [the pointwise comparison](GeometricEvaluationProof.md)
with the rank, descent and constructibility results of `weil-conjectures` at
`a25955cde4f85f67bef3149a6efc3efe20c22132`.

## From rank zero to vanishing on a stratum

Suppose an internal module $M$ is locally finitely presented and every point
belongs to `stalkZeroLocus ℓ M`. Choose a pro-étale cover on which the pullbacks
of $M$ are finitely presented. By `mem_stalkZeroLocus_iff_fiberRankFun_eq_zero`,
the fibre rank function of $M$ vanishes everywhere.

Fix a point on a member of the cover. On an affine open neighbourhood $W$ of
that point, the pullback of $M$ is the cokernel of a matrix $\varphi$ between
finite free modules. For each $w\in W$, `exists_hasFiberRank_cokernel` gives a
rank for this cokernel at $w$. Transporting the rank through the presentation
isomorphism and applying `HasFiberRank.eq_fiberRankFun` identifies it with the
rank of $M$ at the image of $w$. Thus the rank is zero on **all** of $W$.
The constant rank theorem `exists_isOpenImmersion_cokernel_iso_finiteFree`
now gives a smaller open neighbourhood of the chosen point on which the
cokernel is free of rank zero, hence zero. The isomorphism `upperStarComp`
compares the successive pullbacks with pullback by the composite.

These neighbourhoods form an open cover of each member of the original cover.
An open cover is also a pro-étale cover, so `isZero_of_forall_isZero_upperStar_cover`
applies twice, first on each member and then on the base. This proves
`isZero_of_locallyPresented` without a noetherian hypothesis.

## From the strata to the scheme

For a constructible module $M$ with zero fibres, `isZero_fiber_iff` puts every
point in `stalkZeroLocus ℓ M`. Choose a finite stratification witnessing
constructibility. On each stratum the pullback is locally finitely presented,
and `mem_stalkZeroLocus_iff_of_isImmersion` gives vanishing at every point
there. The preceding argument shows that each such pullback is zero.

The strata embed into $X$, so their underlying spaces are noetherian and
the immersions are quasi-compact. Together the immersions cover $X$.
For this finite family, `eq_zero_of_forall_upperStar_map_eq_zero_addCommGrp`
detects vanishing of morphisms of sheaves of abelian groups. Apply it to the
identity of the underlying sheaf of $M$. By `upperStarObjXIso`, each pullback
of this sheaf is the underlying sheaf of the zero module on the corresponding
stratum. The identity therefore vanishes, which proves that $M$ is zero.
This is the reverse implication of `isZero_iff_fibers`.

## Isomorphisms and complexes

For a map $f$ between constructible modules, `isConstructibleModuleObject_serre_padicAlgCl`
gives constructibility of its kernel and cokernel. Geometric evaluation preserves
finite limits and finite colimits, so `PreservesKernel.iso` and
`PreservesCokernel.iso` identify their fibres with the kernel and cokernel of
each fibre map. If all these maps are invertible, both objects have zero fibres
and thus vanish by `isZero_iff_fibers`. Then $f$ is mono and epi in an abelian
category, hence invertible. This proves the detection direction of
`isIso_iff_fibers`.

For $K$ in `Db ℓ X`, `ordinary_constructible` reads constructibility of each
$\mathcal H^i K$ from the definition. Apply the two module tests in each degree.

* In `isZero_iff_stalks`, `isZero_of_forall_isZero_homology` gives vanishing of
  the ambient derived object. Faithfulness of the inclusion then gives
  $\mathrm{id}_K=0$.
* In `isIso_iff_stalks`, `DerivedCategory.isIso_iff` gives invertibility in the
  ambient derived category. The fully faithful inclusion reflects isomorphisms.

The forward implications use preservation of zero objects by additive functors
and preservation of isomorphisms by all functors. These tests do not assert
that arbitrary derived morphisms are determined by their stalk maps.
