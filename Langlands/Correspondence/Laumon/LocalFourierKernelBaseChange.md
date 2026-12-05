# Base change of the local Fourier kernels to the extended constants: coordinates

This file holds the ingredients for the base change of the local Fourier
kernels of Laumon (2.5.2) along a finite extension `k ⊂ k₁` inside the
geometric constants. Laumon, *Transformation de Fourier, constantes
d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
(2.5.2), printed p. 165.

`kernelPullbackIso` is a general isomorphism of functors. Let
`J ⋙ A ⋙ (- ⊗ K) ⋙ E` be a kernel construction and `P` a functor. Take a
monoidal functor `F` with an exchange `eE : F ⋙ E₁ ≅ E ⋙ P`, an
identification `eA : A ⋙ F ≅ A₁` and an identification `eK : F K ≅ K₁`. Then
the composite with `P` is isomorphic to `J ⋙ A₁ ⋙ (- ⊗ K₁) ⋙ E₁`. The
isomorphism is the composite of `eE`, the commutation of `F` with tensoring
(`Functor.Monoidal.commTensorRight`), `eK` and `eA`, whiskered suitably.

The other results concern the coordinates of the phases.

- `fourierPlane_hom_eq_snd`: the structure map of the plane `𝔸¹ × 𝔸¹` over
  `Spec k` is the second projection followed by the structure map of the
  line.
- `LocalFourierPhase.planeMap_over`: the coordinates `planeMap` of a phase lie
  over `Spec k` through the chart. The proof treats the three phases
  separately with `puncturedEndToLine_over` and `endTraitToChart_over`.
- `isPullback_fourierPlaneBaseChange`: the plane over `k₁` is the base change
  of the plane over `k` along `Spec k₁ ⟶ Spec k`, with
  `fourierPlaneBaseChange` as the map of planes. It pastes the cartesian
  square of the second projection (from
  `Langlands.Correspondence.Laumon.FourierFiniteBaseChange`) with the
  cartesian square of the line (`AffineSpace.isPullback_map`).
- `constantExtensionMap_comp_endConstantHom` and
  `constantExtensionMap_endTraitBase`: when `k ⊂ k₁` agrees with the
  geometric constants (`hc`), the constants of `k` reach the extended
  constants of the changed chart through `k₁`. On spectra, the base
  `Spec R₁ ⟶ Spec R ⟶ Spec k` of the changed chart factors through
  `Spec k₁`. The first holds because `strictGenericHom` is injective.
- `exists_isLocalFourierChangedPlaneMap`: the coordinates `p₁` of a phase
  over `k₁` exist (`IsLocalFourierChangedPlaneMap`). They are the lift into
  the cartesian square `isPullback_fourierPlaneBaseChange` of the
  coordinates `planeMap` on `U_φ ×_X X₁` and of the map to `Spec k₁` through
  the extended constants. The two agree over `Spec k` by `planeMap_over` and
  `constantExtensionMap_endTraitBase`.
- `isPullback_changedDomain`: the changed open `U_φ ×_X X₁` of a phase is the
  pullback of its open `U_φ` along the projection `X₁ ⟶ X` of the changed
  chart, with `changedInclusion` as the inclusion.
- `changedDomain_source`: the source coordinate of the changed open, through
  `U_φ` and through `X₁`, agree.
