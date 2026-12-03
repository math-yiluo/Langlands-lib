# The extended Fourier kernel as a twist of the kernel of the constant coefficient

The module `Langlands.Correspondence.Laumon.InfiniteKernelFactorization` writes the extended
Fourier kernel `B̄_K` of a bounded constructible complex `K` on the affine line as the tensor
product of the kernel `B̄_ℚ̄ℓ` of the constant coefficient with a complex coming from `K`, and
transports this to the chart at `∞'`.

Notation (that of `Langlands.Correspondence.Laumon.FourierRealization` and
`Langlands.Correspondence.Laumon.KernelAcyclicity`): `k` is a finite field, `ℓ ≠ char k` a prime,
`ψ : k → ℚ̄_ℓ = PadicAlgCl ℓ` an additive character and `Λ = Profinite.padicAlgClRingObj ℓ`.
`A` and `A'` are the source and dual affine lines, `D` and `D'` their projective completions,
and `j : A ↪ D` the chart (`fourierDualChart k`, used for the source line as in
`infiniteFourierSpecialToSource`). On `A × A'` the kernel is `pr₁^* K ⊗ Lψ(xx')`;
`extendedFourierKernel k ℓ ψ` extends it by zero along `A × A' ↪ D × A'` and then along
`D × A' ↪ D × D'`, giving `B̄_K`. The map `q : D × D' → D` is the first projection
(`fourierCompletedSourceProjection`, the map `ℙ¹(D' → Spec k)` of projective lines). On the chart
at `∞'`, `fst` is the projection `(D × D') ×_{D'} T_∞' → D × D'`
(`pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k)`), and
`infiniteFourierChartKernel ℓ ψ K` is `fst^*(B̄_K[1])`. For a morphism `f`, `f^*` is the derived
pullback `L((f)^*⟦Λ⟧)`, and `D(j_!)` the levelwise extension by zero.

## Declarations

| Declaration | Content |
| --- | --- |
| `isoPullback_inv_affineChart_map_map` | for `f = c ≫ d : X ⟶ S`, the open immersion `𝔸¹_S ×_S X ≅ 𝔸¹_X ↪ ℙ¹_X` followed by `ℙ¹(c)` and `ℙ¹(d)` equals the first projection `𝔸¹_S ×_S X ⟶ 𝔸¹_S` followed by the chart `𝔸¹_S ↪ ℙ¹_S` |
| `fourierKernelCharts_comp_sourceProjection k` | `(A × A' ↪ D × A') ≫ (D × A' ↪ D × D') ≫ q = pr₁ ≫ j` |
| `isOpenImmersion_fourierDualChart_projectiveLine k` | instance: `j` is an open immersion when its target is written as `ProjectiveLine (Spec k)` |
| `tensorUnitSwapIso X L U e` | in a braided monoidal category, `X ⊗ L ≅ (U ⊗ L) ⊗ X` for `e : 𝟙 ≅ U` |
| `fourierCompletedSourceProjection` | the first projection `q : D × D' ⟶ D` |
| `extendedFourierSourceFactor ℓ K` | the complex `q^*(D(j_!) K)` on `D × D'` |
| `extendedFourierKernelUnitTensorIso ℓ ψ K` | `B̄_K ≅ B̄_ℚ̄ℓ ⊗ q^*(D(j_!) K)` |
| `infiniteFourierChartKernelUnitTensorIso ℓ ψ K` | `infiniteFourierChartKernel ℓ ψ K ≅ (fst^* B̄_ℚ̄ℓ ⊗ fst^* q^*(D(j_!) K))[1]` |
| `infiniteFourierChartKernelUnitShiftIso ℓ ψ` | `infiniteFourierChartKernel ℓ ψ 𝟙 ≅ (fst^* B̄_ℚ̄ℓ)[1]` |

Here `B̄_ℚ̄ℓ` is `((extendedFourierKernel k ℓ ψ).obj (𝟙_ _)).obj`, the extended kernel of the
monoidal unit `𝟙_ _` of the bounded constructible complexes on `A` (the constant complex `ℚ̄_ℓ`
in degree `0`).

## Constructions and proofs

- `isoPullback_inv_affineChart_map_map`: `ℙ¹(c) ≫ ℙ¹(d) = ℙ¹(f)` (`ProjectiveSpace.map_comp`),
  the square `𝔸¹(f) ≫ (𝔸¹_S ↪ ℙ¹_S) = (𝔸¹_X ↪ ℙ¹_X) ≫ ℙ¹(f)` (`affineTraceChart_isPullback`
  of weil-conjectures), and the inverse of the comparison `𝔸¹_X ≅ 𝔸¹_S ×_S X` followed by
  `𝔸¹(f)` is the first projection (`IsPullback.isoPullback_inv_fst`).
- `fourierKernelCharts_comp_sourceProjection` is that lemma for `X = A'`, `S = Spec k`,
  `c = j`, `d = D → Spec k`: the two open immersions of the kernel are, up to the identification
  `A × A' ≅ 𝔸¹_{A'}`, the chart `𝔸¹_{A'} ↪ ℙ¹_{A'}` and `ℙ¹(j) : ℙ¹_{A'} ↪ ℙ¹_D`.
- `isOpenImmersion_fourierDualChart_projectiveLine` is the open immersion instance of the
  standard chart `ProjectiveLine.affineChart (Spec k)`. It is stated separately because
  instance search does not identify the target of `fourierDualChart k` with
  `ProjectiveLine (Spec k)`.
- `extendedFourierKernelUnitTensorIso`: on `A × A'`, `pr₁^* K ⊗ Lψ ≅ (pr₁^* 𝟙 ⊗ Lψ) ⊗ pr₁^* K`
  by `tensorUnitSwapIso`, using the braiding of the derived category
  (`DerivedCategory.braidedCategory'`) and the unit isomorphism `𝟙 ≅ pr₁^* 𝟙` of the monoidal
  functor `pr₁^*` (`Functor.Monoidal.εIso`). Extending by zero along both open immersions and
  applying `Langlands.ProEtale.openImmersionLowerShriekTwoTensorIso` (module
  `Langlands.AlgebraicGeometry.ProEtaleZeroExtensionProjection`) to the square
  `fourierKernelCharts_comp_sourceProjection` gives `B̄_ℚ̄ℓ ⊗ q^*(D(j_!) K)`.
- `infiniteFourierChartKernelUnitTensorIso` applies `fst^*` to the shift by `1` of the previous
  isomorphism, commutes `fst^*` with the shift (`Functor.commShiftIso`) and splits `fst^*` of the
  tensor product by the monoidal structure of `fst^*` (`Functor.Monoidal.μIso`).
- `infiniteFourierChartKernelUnitShiftIso` is the commutation of `fst^*` with the shift.

The shift is kept outside the tensor product in the last two isomorphisms. With the instances
of `KernelAcyclicity` switched off (`CategoryTheory.sfbRegularAbMonoidal`,
`CategoryTheory.sfbRegularAbSymmetric`, `WeilConjectures.CompletedCoefficientPushforward.hasDerived`),
the commutation of `- ⊗ G` with shifts is not available as an instance in this module.

## Mathematical role

On `U × D'` for an open `U ⊆ A`, `q^*(D(j_!) K)` is the pullback of `K|_U`; when the cohomology
sheaves of `K|_U` are lisse it is dualizable, and the isomorphisms above exhibit the kernel there
as the kernel of `ℚ̄_ℓ` twisted by a dualizable complex. The module
`Langlands.Correspondence.Laumon.InfiniteChartLisseReductionProof` uses this to derive the
vanishing of the vanishing cycles over the lisse locus at `∞'` (a bounded-complex form of Laumon
1987, Proposition (2.3.3.1)(i), printed p. 161) from the case `K = ℚ̄_ℓ`. Laumon's own proof of
(2.3.3.1)(i) instead invokes the universal strong local acyclicity theorem (1.3.1.2), printed
p. 146, with `A₁ = A'`, `D₁ = D'` and `A₂ = A`.

The isomorphism itself is the projection formula behind Laumon's expression of the compactified
Fourier transform (Laumon 1987, (1.4.1) and (1.4.1.1), printed p. 148). There the extended kernel
is `L̄(xx') = (a × a')_! L(xx')` on `D × D'`, with `a × a' : A × A' ↪ D × D'`, and the transform
is `R pr'_!(pr^* a_! K ⊗ L̄(xx'))[1]`. The integrand `pr^* a_! K ⊗ L̄(xx')` is the right side
`B̄_ℚ̄ℓ ⊗ q^*(j_! K)` above. The source is G. Laumon, *Transformation de Fourier, constantes
d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987).
