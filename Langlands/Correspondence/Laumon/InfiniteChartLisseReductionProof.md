# Vanishing over the lisse locus at infinity from the constant coefficient case: proof

The module `Langlands.Correspondence.Laumon.InfiniteChartLisseReductionProof` proves
`Langlands.Henniart.Laumon.InfiniteFourierLisseVanishingReductionStatement` of the module
`Langlands.Correspondence.Laumon.InfiniteChartLisseReduction` (theorem
`infiniteFourierLisseVanishingReduction`): `InfiniteFourierUnitVanishingStatement` implies
`InfiniteFourierLisseVanishingStatement`. In words: if the vanishing cycles of the extended
kernel at `∞'` vanish on `A × s̄_∞'` for the constant coefficient `ℚ̄_ℓ`, then for every bounded
constructible `K` on `A` they vanish on `U × s̄_∞'` for every open `U ⊆ A` on which the
cohomology sheaves of `K` are lisse.

The conclusion is a bounded-complex version of Laumon 1987, Proposition (2.3.3.1)(i), printed
p. 161. In Laumon's setting (2.3.1), printed p. 157, the input `K` is a perverse sheaf on `A`,
`U` is its lisse open and `K|_U` is a lisse sheaf placed in degree `−1`. Here `K` is any bounded
constructible complex and `U` any open on which all cohomology sheaves of `K` are lisse; this
contains Laumon's case. Laumon's proof of (2.3.3.1)(i) invokes his universal strong local
acyclicity theorem (1.3.1.2), printed p. 146, with `A₁ = A'`, `D₁ = D'` and `A₂ = A`, for all `K`
at once. The formal proof here instead takes the vanishing for the constant coefficient as its
premise. It twists that case by `K` using the factorization of the extended kernel
(`Langlands.Correspondence.Laumon.InfiniteKernelFactorization`) and the projection formula for
the specialization map with a dualizable factor.

Notation is that of `InfiniteChartLisseReduction` and `InfiniteKernelFactorization`. For a
morphism `f : X ⟶ Spec A` and a ring map `ι : A → endStrictRing k`, `X^nr` is the strict chart
`strictChart ι f`, `i` the inclusion of its special fibre (`(traitNearbyModel ι f).i`), and
`nearbySpecialization Λ f B : i^* B^nr ⟶ Ψ(B^nr)` the specialization map of the pullback `B^nr`
of `B` to `X^nr` (module `Langlands.Correspondence.Laumon.NearbySpecialization`). The vanishing
cycles `vanishingCycles Λ f B` are the third object of the chosen distinguished triangle on this
map (module `Langlands.Correspondence.Laumon.VanishingCycles`).

## Results

| Declaration | Statement |
| --- | --- |
| `preimage_eq_opensRange_strictChartSpecialMap ι f s t W` | for `f : X ⟶ Spec A`, `s : X ⟶ Y`, `t : Y ⟶ Z` and an open `W ⊆ Z`, the preimage of `W` in the special fibre of `X^nr` (under `i ≫ proj ≫ s ≫ t`) is the image of the special fibre of the strict chart of the open `(s ≫ t)⁻¹(W) ⊆ X` |
| `opensRange_ι_comp_le_top a U` | for an open immersion `a : P ⟶ Z` and an open `U ⊆ P`, `a(U) ≤ a(P)`, with `a(P)` written as the image of `⊤ ⊆ P` |
| `isZero_leftDerivedUpperStar_ι_of_le Λ h K hK` | if the derived pullback of `K` to an open `V'` is zero, so is its derived pullback to every open `V ≤ V'` |
| `isDualizable_upperStar_preimage_opensRange Λ s t a U M hM` | for an open immersion `a : P ⟶ Z`, an open `U ⊆ P` with `(U ↪ P)^* M` dualizable, the pullback of `s^* t^* D(a_!) M` to `(s ≫ t)⁻¹(a(U))` is dualizable |
| `isIso_nearbySpecialization_of_shift_tensor Λ f e e₁ hS h₁` | if `B ≅ (T ⊗ S)[1]`, `B₁ ≅ T[1]`, `S` is dualizable and the specialization map of `B₁` is an isomorphism, so is that of `B` |
| `isIso_nearbySpecialization_upperStar_of_shift_tensor Λ f₂ u e e₁ hS h₁` | the same after pullback along `u : X₁ ⟶ X₂`, with `u^* S` dualizable |
| `isZero_vanishingCycles_of_shift_tensor Λ f s t hW e e₁ hS h₁` | for opens `W ≤ W'` of `Z`, `B ≅ (T ⊗ S)[1]`, `B₁ ≅ T[1]` on `X`, and `S` dualizable on `(s ≫ t)⁻¹(W)`: if the vanishing cycles of `B₁` vanish over `W'`, those of `B` vanish over `W` |
| `infiniteFourierLisseVanishingReduction` | `InfiniteFourierLisseVanishingReductionStatement` |

All are in the namespace `Langlands.Henniart.Laumon`. The results before the last one are
stated for arbitrary schemes, morphisms and commutative coefficient ring objects `Λ`.

## Proofs

- `preimage_eq_opensRange_strictChartSpecialMap`: with `O = (s ≫ t)⁻¹(W)` and
  `u = O.ι`, the squares of strict charts and of special fibres along `u` are Cartesian
  (`isPullback_strictChartMap` of `Langlands.Correspondence.Laumon.IsolatedNearbyCycles`,
  `isPullback_strictChartSpecialMap` of
  `Langlands.Correspondence.Laumon.StrictChartFibreSquares`), and the image of an open
  immersion in a Cartesian square is the preimage of the image of the opposite side
  (`opensRange_eq_preimage_of_isPullback` in `ChartSpecializationRestriction`). This gives the image of the special
  fibre of `O^nr` as `i⁻¹(proj⁻¹(O))`, which is the left side by the definition of preimages under
  composites. The open immersion hypotheses are passed explicitly
  (`isOpenImmersion_strictChartMap`, `isOpenImmersion_strictChartSpecialMap`) because the
  target of `i` is `(traitNearbyModel ι f).total`, which instance search does not unfold to
  `strictChart ι f`.
- `opensRange_ι_comp_le_top`: `(U.ι ≫ a)` has image `a(U)` (`Scheme.Hom.opensRange_comp`,
  `Scheme.Opens.opensRange_ι`), and images are monotone (`Scheme.Hom.image_mono`).
- `isZero_leftDerivedUpperStar_ι_of_le`: `V.ι` factors as `X.homOfLE h ≫ V'.ι`; the comparison
  `leftDerivedUpperStarCompOfEq` identifies the pullback to `V` with the pullback along
  `X.homOfLE h` of the pullback to `V'`, and additive functors preserve zero objects.
- `isDualizable_upperStar_preimage_opensRange`: with `O = (s ≫ t)⁻¹(a(U))` and
  `r : O ⟶ U` the restriction of `s ≫ t` followed by `a(U) ≅ U`, one has
  `(r ≫ U.ι) ≫ a = O.ι ≫ s ≫ t`. Composing pullbacks (`leftDerivedUpperStarComp`) and
  `Langlands.ProEtale.leftDerivedUpperStarLowerShriekIsoOfEq` (module
  `Langlands.AlgebraicGeometry.ProEtaleZeroExtensionProjection`) identify the complex with
  `r^*((U ↪ P)^* M)`. Pullback is monoidal, so it preserves dualizable objects
  (`IsDualizable.map`).
- `isIso_nearbySpecialization_of_shift_tensor`: let `P` be the pullback to `X^nr`. By
  `isIso_chartSpecialization_iff_of_iso` (module `ChartSpecializationRestriction`) the
  specialization map is an isomorphism for one complex if and only if for any isomorphic one.
  From `B₁ ≅ T[1]` and the commutation of `P` with shifts, the map is an isomorphism for
  `(P T)[1]`, hence for `P T` (shift by `-1`, `isIso_chartSpecialization_shift` of
  `Langlands.Correspondence.Laumon.ChartSpecializationTwist`, and `T[1][-1] ≅ T`). Then
  `isIso_chartSpecialization_tensor` (same module) gives it for `P T ⊗ P S`, since `P S` is
  dualizable, and a shift by `1` for `(P T ⊗ P S)[1] ≅ P B` (monoidal structure of `P`).
- `isIso_nearbySpecialization_upperStar_of_shift_tensor` applies the previous lemma to
  `u^* B ≅ (u^* T ⊗ u^* S)[1]` and `u^* B₁ ≅ (u^* T)[1]`.
- `isZero_vanishingCycles_of_shift_tensor`: by `preimage_eq_opensRange_strictChartSpecialMap`
  and `isZero_upperStar_vanishingCycles_iff` (module `ChartSpecializationRestriction`), the
  vanishing cycles of a complex vanish over `W` exactly when the specialization map of its
  pullback to `O = (s ≫ t)⁻¹(W)` is an isomorphism (pullback along `u = O.ι`, `f₁ = u ≫ f`).
  The hypothesis over `W'` restricts to `W` by `isZero_leftDerivedUpperStar_ι_of_le`, and the
  previous lemma passes from `B₁` to `B`.
- `infiniteFourierLisseVanishingReduction`: fix `k`, `ℓ`, `ψ ≠ 1`, `K` and `U` with lisse
  cohomology sheaves. Apply `isZero_vanishingCycles_of_shift_tensor` with
  `f` the projection of the chart at `∞'` to its trait, `s = fst`, `t = q`,
  `W = j(U) ≤ W' = j(A)` (`opensRange_ι_comp_le_top`), the isomorphisms
  `infiniteFourierChartKernelUnitTensorIso` and `infiniteFourierChartKernelUnitShiftIso` (module
  `Langlands.Correspondence.Laumon.InfiniteKernelFactorization`), so `T = fst^* B̄_ℚ̄ℓ` and
  `S = fst^* q^*(D(j_!) K)`, and the hypothesis `InfiniteFourierUnitVanishingStatement` at
  `k`, `ℓ`, `ψ`. The open `infiniteFourierLisseSpecialOpen k U` is by definition the preimage
  of `j(U)` under the map of the special fibre to `D`, so the goal has the required form. The
  dualizability of `S` on `(fst ≫ q)⁻¹(j(U))` is `isDualizable_upperStar_preimage_opensRange`
  applied to `Langlands.ProEtale.isDualizable_leftDerivedUpperStar_ι_of_isAdicLisseSheaf` (module
  `Langlands.AlgebraicGeometry.ProEtaleLisseCohomologyDualizable`): a bounded constructible
  complex whose cohomology sheaves are adic lisse on `U` has dualizable restriction to `U`.
  That lemma needs `char k` to be prime, which holds for a finite field
  (`CharP.char_is_prime`).

The theorem reports only `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.

The source is G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987).
