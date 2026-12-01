# The stalk ranks of the arithmetic Fourier transform

`Langlands.Henniart.Laumon.fourierStalkEulerCharacteristic` proves
`FourierStalkEulerCharacteristicStatement` of [the ranks of the Fourier transform](FourierRanks.md).
Fix a finite field `k`, a prime `ℓ ≠ char k`, an additive character `ψ : k → E = PadicAlgCl ℓ`
and a bounded constructible complex `K` on `A = fourierLine k`, and let
`K' = FTψ(K) = boundedConstructibleArithmeticFourier k ℓ ψ K`. With the signed stalk rank
`r_z = stalkRank` and the compact-support Euler characteristic `χ_c = compactEulerCharacteristic`
of the module `EulerPoincare`, both computed from the Weil realization, the three parts are:

1. `r_a(K') = −χ_c(A_k̄, K ⊗ Lψ(a x))` at the closed point `a ∈ k`, where
   `Lψ(a x) = fourierFibreKernel k ℓ ψ a`;
2. `r_0(K') = −χ_c(A_k̄, K)` at the origin;
3. `r_z(K') = −χ_c(A_k̄, K_{k₁} ⊗ L_{ψ∘Tr}(a₁ x))` at the closed point `z` of `A` under the
   rational point `a₁` of `A_{k₁}`, for a finite field `k₁` with `Algebra k k₁` and
   `ℓ ≠ char k₁`. Here `K_{k₁} = fourierBaseChange k ℓ k₁ K` and the kernel is
   `fourierFibreKernel k₁ ℓ (traceCharacter k ψ k₁) a₁`, the right side being computed over
   `k₁`.

Laumon begins the proof of Proposition (2.3.1.1), p. 158, with this identity: by proper base
change, `r_{s'}(K') = −χ_c(A_k̄, K_k̄ ⊗ Lψ(x s̄'))` for each closed point `s'` of `A'` (the points
`|A'|` of (0.3), p. 134), where `s̄'` is a chosen geometric point over `s'` with values in `k̄`, as
in (0.4). The proof here
obtains the stalk at a rational point from weil-conjectures' computation of the stalks of its
Fourier transform of Weil complexes, which uses proper base change, and reduces the points of
higher degree to rational points by base change to `k₁`. That reduction uses the module
[stalk dimensions under a finite extension of the base field](StalkDimensionBaseChange.md).

## Invariance under isomorphism

The [Weil realization and Euler characteristic module](WeilRealizationEulerCharacteristic.md) supplies the following invariance results.

`compactCohomologyDimension_congr` and `compactEulerCharacteristic_congr`: isomorphic complexes
have the same compactly supported cohomology dimensions and Euler characteristic. The Weil
realization carries the isomorphism to an isomorphism of Weil complexes, and weil-conjectures'
`WeilComplex.compactlySupportedCohomologyEquivOfIso` gives linear isomorphisms of their compactly
supported cohomology.

## Part 1: rational points

**Tensoring with the fibre kernel.** `fourierFibreWeilTensorIso` is a natural isomorphism

`(− ⊗ Lψ(a x)) ⋙ R ≅ R ⋙ (− ⊗ ℒ_{ψ(a x)})`,

where `R = weilRealization k ℓ (fourierLine k)` and the right side tensors Weil complexes with
weil-conjectures' lisse Artin–Schreier sheaf `artinSchreier ψ a` (`WeilComplex.tensorLisse`). It
is an instance of `weilRealizationLisseTensorIsoOfSheafComparison` of the module
`WeilRealizationTensor`, applied to

- the sheaf `B = condensedArtinSchreierSheafOf … (linearFunction k a)`, the Artin–Schreier sheaf
  of `a x` with coefficients `Λ`, with an isomorphism `eK` from the fibre kernel to `B` placed in
  degree `0` (part (2) of `arithmeticFourierFibre`);
- the flatness of `B`, `condensedArtinSchreierSheafOf_linearFunction_flat`: weil-conjectures'
  `Etale.prop_kernel_lisse` (its branch for condensed coefficients over a finite field) gives
  `B ⊗ B⁻ ≅ 𝟙`, with `B⁻` the Artin–Schreier sheaf of `a x` for the inverse character, and
  `ObjectProperty.flat_of_tensorIso` concludes. Its hypotheses are that `card k` is a unit in
  the global sections of `Λ`, which holds because it is nonzero in `E`, and that `Λ` is an
  admissible coefficient ring;
- the comparison of `B`, descended to the geometric fibre (`geometricFiberWeilLowerStar`), with
  the Weil sheaf `artinSchreier ψ a` in the condensed model. This is
  `nonempty_fourierFibreKernelSheaf_comparison`, the result `arithmeticArtinSchreierWeilComparison`
  of the module `ArtinSchreierWeilPullback`, which is stated for the structure morphism
  `affineLine k ↘ Spec k` and transferred to `(fourierLine k).hom`;
- `tensorRightCompGeometricFiberWeilLowerStarIso` (module `GeometricFiberWeilTensor`), by which
  descent to the geometric fibre commutes with tensoring with `B`, and
  `ProEtaleWeilSheaf.tensorFunctorCompToCondensedIso` (module
  `NativeCondensedWeilTensorCanonical`), which compares the tensor product of Weil sheaves with
  its condensed model.

The two morphisms `affineLine k ↘ Spec k` and `(fourierLine k).hom` are definitionally equal,
but checking this inside the types of the comparison is expensive for the kernel. The private
structure `SheafComparisonData` packages a scheme, its morphism to `Spec k`, a condensed sheaf and
a Weil sheaf; the two packages are equal by `rfl`, and `congrArg` along the predicate
`SheafComparisonData.IsCompared` moves the comparison from one to the other.

**The stalk dimensions.** `stalkDimension_arithmeticFourier_rationalPoint`: at the closed point
`z = a` (`hz : z.1 = fourierPoint k a`), the `i`-th stalk dimension of `K'` is the dimension of
`H_c^{i+1}(A_k̄, K ⊗ Lψ(a x))`. `fourierPoint_eq_rationalPoint` says that `fourierPoint k a` is
weil-conjectures' `affineLine.rationalPoint k a` by definition, so `z` is that point. The
dimension equality comes from three linear isomorphisms:

- the stalk of `𝓗ⁱ(R K')` is the stalk of `𝓗ⁱ(FT_ψ(R K))`, by the natural isomorphism
  `FTψ ⋙ R ≅ R ⋙ fourierTransform ψ` of `arithmeticFourierWeilComparison` and
  `stalkLinearEquivOfIso`;
- weil-conjectures' `nonempty_equiv_stalk_homologySheaf_fourierTransform_rationalPoint`: the stalk
  of `𝓗ⁱ FT_ψ(L)` at the rational point `a` is `H_c^{i+1}(𝔸¹ ⊗ k̄, L ⊗ ℒ_{ψ(a x)})` for a Weil
  complex `L`, here `L = R K`;
- `fourierFibreWeilTensorIso` applied to `K`, with
  `WeilComplex.compactlySupportedCohomologyEquivOfIso`, identifies this with the compactly
  supported cohomology of `R(K ⊗ Lψ(a x))`.

**The signed sum.** `finsum_negOnePow_mul_add_one` is the reindexing
`Σᶠ_i (−1)ⁱ d(i+1) = −Σᶠ_n (−1)ⁿ d(n)` for every `d : ℤ → ℤ`, by `finsum_comp_equiv` along
`n ↦ n + 1`. It needs no finiteness of the support, since both sides are `0` when the support is
infinite. `stalkRank_arithmeticFourier_rationalPoint` substitutes the stalk dimensions into
`stalkRank` and applies it to `d(n) = dim H_c^n(A_k̄, K ⊗ Lψ(a x))`, which is part 1.

## Part 2: the origin

`stalkRank_arithmeticFourier_origin`: part (3) of `arithmeticFourierFibre` gives `Lψ(0·x) ≅ 𝟙`.
Part 1 at `a = 0` and `compactEulerCharacteristic_congr` for `K ⊗ Lψ(0·x) ≅ K ⊗ 𝟙 ≅ K`
(`whiskerLeftIso` and the right unitor) give `r_0(K') = −χ_c(A_k̄, K)`.

## Part 3: points of higher degree

`fourierLineBaseChange_comp_hom`: the base change map `A_{k₁} → A` lies over
`Spec k₁ → Spec k` (`AffineSpace.map_over`).

`stalkRank_arithmeticFourier_baseChangePoint`: let `z₁ = affineLine.rationalPoint k₁ a₁`, the
closed point `a₁` of `A_{k₁}`. Its image under `fourierLineBaseChange k k₁` is
`fourierBaseChangePoint k k₁ a₁ = z`. Then

- `stalkRank_schemeUpperStar` of the module `StalkDimensionBaseChange` gives
  `r_z(K') = r_{z₁}((K')_{k₁})`, the right side computed over `k₁`;
- `fourierCommutesWithFiniteBaseChange` (Laumon (1.2.2.9)) gives
  `(FTψ K)_{k₁} ≅ FT_{ψ∘Tr}(K_{k₁})`, so by `stalkRank_congr`
  `r_{z₁}((K')_{k₁}) = r_{z₁}(FT_{ψ∘Tr}(K_{k₁}))`;
- part 1 over `k₁`, for the character `traceCharacter k ψ k₁` and the complex `K_{k₁}`, gives
  `r_{z₁}(FT_{ψ∘Tr}(K_{k₁})) = −χ_c(A_k̄, K_{k₁} ⊗ L_{ψ∘Tr}(a₁ x))`.

## The statement

`fourierStalkEulerCharacteristic` introduces `k`, `ℓ`, `ψ` and `K` and assembles the three
parts from `stalkRank_arithmeticFourier_rationalPoint`, `stalkRank_arithmeticFourier_origin` and
`stalkRank_arithmeticFourier_baseChangePoint`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`: Proposition (2.3.1.1)
  and the first sentence of its proof, p. 158; Proposition (1.2.2.9), p. 144, for the
  compatibility of the transform with base change.

## External declarations and their axioms

`fourierStalkEulerCharacteristic`, and every declaration of this module and of
`StalkDimensionBaseChange`, depends only on `propext`, `Classical.choice` and `Quot.sound`. This
was checked with `#print axioms` in the pinned environment. The proof uses the Library theorems
`arithmeticFourierWeilComparison`, `arithmeticFourierFibre`,
`arithmeticArtinSchreierWeilComparison` and `fourierCommutesWithFiniteBaseChange`, and the
weil-conjectures results `nonempty_equiv_stalk_homologySheaf_fourierTransform_rationalPoint` and
`Etale.prop_kernel_lisse`.

As in the module `FourierRealization`, the file removes two global weil-conjectures instances
with `attribute [-instance]`: `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`. With them removed, the instances
found are the ones the imported operations are stated with. `fourierFibreWeilTensorIso` sets
the options `backward.isDefEq.respectTransparency` and `backward.isDefEq.respectTransparency.types`
to `false` locally, as `weilRealizationLisseTensorIsoOfSheafComparison` does.
