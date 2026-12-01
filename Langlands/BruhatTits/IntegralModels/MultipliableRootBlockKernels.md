# Special-fibre kernels between block models of a multipliable root

Module `Langlands.BruhatTits.IntegralModels.MultipliableRootBlockKernels`. All declarations
are at an arbitrary universe `u`, in namespace `Langlands.BruhatTits.IntegralModels` except
`specialFibreKernel_properties_of_blocks`, which is in namespace
`Langlands.Geometry.Building.ValuedUnitaryRootGroupCoordinates`.

## Purpose

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma C.5.3 (printed p. 705,
PDF p. 736) states that for depths `r ≤ s` the natural map between the special fibres of the
root-group models at depths `s` and `r` has a smooth, connected, unipotent kernel. For a
multipliable root `a` (one whose double `2a` is again a relative root) the constant-depth
models used in KP §8.5 are models of the block `U_{a,x,r} U_{2a,x,r}` (the root-group model
for the constant concave function `r`), and the same kernel statement is needed for them. KP
Lemma C.5.3 itself is stated for the single-depth models `𝒰_{a,x,r}`; the block models are the
models `𝒰_{a,x,r,r}` of KP Proposition C.5.1, obtained there by restriction of scalars from the
models `X_{r,s}` of the unitary root group, for which the kernel statement at independent
depths is KP Lemma C.4.4 (printed p. 701). This module transports the kernel conclusion from one
explicit pair of models to every pair of smooth models with the same integral points. The
transport lemmas are internal and do not come from the literature.

## Contents

In the first three statements `R` is a local domain with fraction field `K` (for the second
one a domain suffices), and `U`, `W`, `G` are group schemes over `K`. For a homomorphism of
models `f`, `kernel f.specialFibreMap` is the scheme-theoretic kernel of the induced map of
special fibres.

* `specialFibreKernel_properties_of_retarget`: let `e : U ≅ W` be an isomorphism of group
  schemes over `K`, `N, N'` smooth models of `U` and `Q, Q'` smooth models of `W`, with `e`
  mapping the integral points of `N` and `N'` onto those of `Q` and `Q'`. If smooth
  homomorphisms extend over `R` (`IntegralModel.HasSmoothHomExtension`), and one homomorphism
  `ψ : Q' → Q` extending the identity has smooth, connected, unipotent special-fibre kernel,
  then so does every homomorphism `f : N' → N` extending the identity.

  Proof: retarget `N` and `N'` along `e` (`IntegralModel.retarget`, which keeps the group
  scheme over `R` and composes the generic identification with `e`). The retargeted models
  and `Q`, `Q'` have the same integral points, so the extension property gives homomorphisms
  in both directions, hence model isomorphisms (`IntegralModel.Iso.ofHoms`). The homomorphism
  `f` is also a homomorphism of the retargeted models, with the same special-fibre map, and
  `IntegralModel.Iso.specialFibreKernel_properties` transfers the kernel properties from `ψ`.

* `integralPoints_map_eq_of_image_eq`: if `e : U ≅ W` satisfies `e ≫ p = q` for
  homomorphisms `q : U → G`, `p : W → G` with `p` injective on rational points, and models
  `N` of `U` and `Q` of `W` have integral points with the same image in `G(K)`, then `e` maps
  the integral points of `N` onto those of `Q`.

* `specialFibreKernel_properties_of_representations`: the combination of the two previous
  results for two representatives `q : U → G` and `p : W → G` of the same subgroup functor
  (`SubgroupFunctor.IsRepresentedBy`). The isomorphism is
  `SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy`, and injectivity of `p` on rational
  points comes from `p` being a monomorphism.

* `ValuedUnitaryRootGroupCoordinates.specialFibreKernel_properties_of_blocks`: let `a` be a
  relative root whose double `2a` is a relative root, and let `P` be valued unitary coordinates
  of `a` (`ValuedUnitaryRootGroupCoordinates`, with root group `R_{E/K} U_{L/E}` and inclusion
  `P.inclusion`) satisfying `P.IsDoubleRootCentral`. Let `q : U → G` represent the root subgroup
  of `a`, and let `M, M'` be smooth models of `U` over a valuation ring `O` equal to the
  valuation ring of the maximal unramified field, whose integral points map in `G(K)` onto the
  blocks `U_{a,x,r} U_{2a,x,r}` and `U_{a,x,s} U_{2a,x,s}` for real depths `r ≤ s`. If smooth
  homomorphisms extend over `O`, every homomorphism `M' → M` extending the identity has
  smooth, connected, unipotent special-fibre kernel.

  Proof: after identifying `O` with the valuation ring of the maximal unramified field, the
  block models `P.blockModel x r` and `P.blockModel x s` (module `MultipliableRootBlockModels`)
  are smooth (`blockModel_isSmooth`), their integral points map onto the two blocks
  (`blockModel_integralPoints_map`), and `exists_blockModel_transition` (module
  `MultipliableRootBlockTransitions`) gives a homomorphism between them extending the identity
  with smooth, connected, unipotent special-fibre kernel. Since `P.inclusion` represents the
  root subgroup (`P.isRootSubgroup`), `specialFibreKernel_properties_of_representations`
  transfers the properties to `M' → M`.

* `multipliableRootBlockKernel : MultipliableRootBlockKernelStatement` (the proposition of the
  module `MinimalCongruentFactorModels`): for a multipliable relative root `a`, depths
  `r ≤ s` in `ℝ≥0`, and smooth models `M, M'` of a representative of the root subgroup of `a`
  whose integral points map onto the blocks at depths `r` and `s`, every homomorphism
  `M' → M` extending the identity has smooth, connected, unipotent special-fibre kernel.

  Proof: `exists_valuedUnitaryRootGroupCoordinates_double` (module
  `MultipliableRootGroupDoubleCoordinates`) supplies coordinates `P` with
  `P.IsDoubleRootCentral`; the valuation ring of the maximal unramified field is
  `fixedFieldIntegers F` (`MaximalUnramified.valuationSubring_eq`), smooth homomorphisms extend
  over it (`IntegralModel.fixedField_hasSmoothHomExtension`), and
  `specialFibreKernel_properties_of_blocks` applies.
