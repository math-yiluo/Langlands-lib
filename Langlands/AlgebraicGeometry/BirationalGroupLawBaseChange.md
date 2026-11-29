# Base change of birational group laws

The module `Langlands.AlgebraicGeometry.BirationalGroupLawBaseChange` constructs the base change
of a birational group law (`Langlands.AlgebraicGeometry.BirationalGroupLaw`) along an arbitrary
morphism of base schemes, and proves that strictness on an open subscheme
(`BirationalGroupLaw.IsStrictOn`) is preserved. All schemes are in one universe `u`; no
flatness, finiteness or smoothness hypothesis is used.

## Fibrewise generizations

- `exists_generization_of_isPullback`: let `c : Y' ⟶ Y`, `q' : Y' ⟶ T'`, `q : Y ⟶ T`,
  `g : T' ⟶ T` form a cartesian square (`IsPullback c q' q g`). If `η` is a generization of
  `c y'` with `q η = q (c y')`, there is a generization `η'` of `y'` with `c η' = η` and
  `q' η' = q' y'`.

  Proof: Mathlib's `isPullback_fiberToSpecResidueField_of_isPullback` identifies the
  scheme-theoretic fibre of `q'` over `t' = q' y'` with the base change of the fibre of `q` over
  `g t'` along `Spec κ(t') ⟶ Spec κ(g t')`. A morphism of spectra of fields is flat, so the
  induced morphism of fibres is flat and hence generalizing (`Flat.generalizingMap`). The
  points `y'` and `η` are viewed as points of the fibres (`Scheme.Hom.asFiber`,
  `Scheme.Hom.fiberHomeo`); specialization in the fibre agrees with specialization in the total
  space because the fibre inclusion is an embedding. The generization of `y'` in its fibre
  supplied by the generalizing map is the required point.
- `FibreGenerizationDense.of_isPullback`: in the same square, `FibreGenerizationDense q W`
  implies `FibreGenerizationDense q' (c ⁻¹' W)`. `FibreGenerizationDense.mono` passes to larger
  sets.

## Products

For a cartesian square `h : IsPullback a f' f g` (so `X' = X ×_S S'`), `prodMap h` is the
comparison `X' ×_{S'} X' ⟶ X ×_S X`. `isPullback_prodMap_fst` and `isPullback_prodMap_snd` show
that `X' ×_{S'} X'` is the base change of `X ×_S X` along `a` through either projection (by the
universal properties of the two pullbacks), and `isPullback_prodMap` that it is the base change
along `g` (pasting with `h`).

## The base-changed law

`BirationalGroupLaw.baseChange m h : BirationalGroupLaw f'` has domain
`prodMap h ⁻¹ᵁ m.domain` (`baseChange_domain`) and multiplication `baseChangeMul`, the morphism
into `X'` whose composite with `a` is the restriction of `prodMap h` followed by `m.mul`
(`baseChangeMul_a`) and whose composite with `f'` is the first projection followed by `f'`
(`baseChangeMul_comp`).

- The density of the domain is `FibreGenerizationDense.of_isPullback` for the square
  `isPullback_prodMap`.
- `isPullback_leftTranslation` and `isPullback_rightTranslation`: the universal translations of
  the base-changed law are the base changes of those of `m` along `prodMap h`. The proof pastes
  `isPullback_morphismRestrict` with `isPullback_prodMap` and cancels the bottom square
  (`IsPullback.of_bot`). Hence they are open immersions (base change of open immersions), and
  their images contain the preimages of the images of the translations of `m`
  (`Scheme.image_preimage_eq_of_isPullback`), which gives the two density conditions.
- Associativity: the four test points are mapped to the domain of `m`, the associativity of `m`
  gives the equality after composition with `a`, and the equality after composition with `f'`
  follows from the coordinate conditions; the two components determine a morphism into the
  pullback `X'`.

## Strictness

`BirationalGroupLaw.IsStrictOn.baseChange`: if `m.IsStrictOn X₀`, then
`(m.baseChange h).IsStrictOn (a ⁻¹ᵁ X₀)`, with the open `prodMap h ⁻¹ᵁ U` for the open `U` of
the hypothesis. The containments follow from `prodMap_fst`, `prodMap_snd` and
`baseChangeMul_preimage_le`. Each of the six square-density conditions transfers by
`SquareFibreGenerizationDense.of_isPullback`, which applies `exists_generization_of_isPullback`
to the square `isPullback_prodMap_fst` or `isPullback_prodMap_snd`; for the images of the open
under the translations, `preimage_image_leftTranslation_subset` and
`preimage_image_rightTranslation_subset` show that the preimage of the original set lies in the
corresponding set of the base-changed law.

## Provenance

This is an internal construction. Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
§6.5, proof of Corollary 2, printed p. 157 (literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`; printed page `p` is PDF page `p + 7`), apply
the base change `R → R'` to a strict birational group law and use that the result is a strict
birational group law on `U ⊗_R R'`; the module proves this for the Library's definitions and for
an arbitrary base change.
