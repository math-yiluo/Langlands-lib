# Ingredients of the split word model

The module `Langlands.Endoscopy.Weighted.FacetSplitWordData` collects general
facts used by `Langlands.Endoscopy.Weighted.FacetSplitWordModel`. That module
builds a split chart over a field `k` from a chart over a local field.
All declarations are in the namespace
`Langlands.Endoscopy.Weighted.SplitWordModel`.

## Root data

- `isReduced_of_equiv e`. A root datum `P'` that is equivalent
  (`RootPairing.Equiv P P'`) to a reduced root datum `P` is reduced. The weight
  equivalence `f = e.weightEquiv` sends `P.root (e.indexEquiv.symm a)` to
  `P'.root a`. A pair of roots of `P'` that is linearly dependent over `ℤ` is
  therefore the image under `f` of a linearly dependent pair of roots of `P`,
  since `f` is injective. Reducedness of `P` gives `eq_or_eq_neg` there, and `f`
  carries it over.

## Levi coordinates

- `transportLevi L e`. Here `L : LeviCoordinates p₁ D S` are Levi coordinates
  of a split pinning `p₁` (over any field) and `e` is an equivalence of the root
  data of `p₁` and of a second split pinning `p₂` (over a possibly different
  field). The weight map of the new coordinates is `L.weight` followed by
  `e.weightEquiv`. The index map is `e.indexEquiv.symm` followed by `L.index`.
  The root and pairing conditions follow from those of `L` and the compatibility
  of `e` with roots and coroots. `transportLevi_weight` and
  `transportLevi_index` state the two maps (both by `rfl`).

## Galois pinning data of a split pinning

Let `q : SplitPinning G` be a split pinning of an affine group scheme `G` over
`k`, and `K` a field extension of `k`.

- `galoisPinning q K : GaloisPinningData k K G`. Its torus and inclusion are
  those of `q`, over `k`. The remaining data (reductivity, splitting and
  maximality of the extended torus, root datum, base, pinning) are those of the
  extended pinning `q.baseChangeField (K := K)`.
  `galoisPinning_toSplitPinning` says that its split pinning is
  `q.baseChangeField` (by `rfl`).
- `galoisPinning_galoisAction q K σ`. The Galois action of
  `σ : K ≃ₐ[k] K` on the root datum of these data is trivial. By
  `StarActionIndependence.equiv_ext_of_weightMap` it suffices to check the
  weight map. There the action is the Galois representation on the characters of
  the torus over `k`, which is trivial because that torus is split
  (`TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus`).
- `kernelBaseChange_rootVector q K a`. The comparison
  `Lie.kernelBaseChangeLinearEquiv k K G K` sends the root vector of the
  extended pinning at `q.baseChangeSimpleEquiv a` to the scalar extension
  `lieKernelMapLinear G (Algebra.ofId k K)` of the root vector of `q` at `a`
  (`SplitPinning.baseChangeField_rootVector`, `Lie.schemeScalarExtension_tmul`).

## Galois transport of split torus tangent vectors

For a torus `T` over a field `F` and an extension `K` of `F`, with `T_K` the
base change of `T`:

- `torusTangent T σ ξ`. For `σ : K ≃ₐ[F] K` and a tangent vector `ξ` of `T_K`,
  this applies the coefficient map `lieKernelMap T σ.toAlgHom` on the tangent
  space of `T` over `F`, through the comparison
  `Lie.kernelBaseChangeEquiv F K T K`. `affineBaseChangeEquiv_torusTangent`
  describes the underlying point over the dual numbers.
- `torusTangent_character T σ χ ξ`. The Galois-transported character
  `characterLattice.galoisRepresentation F K T σ χ` takes the value `σ c` on
  `torusTangent T σ ξ`, where `c` is the tangent coordinate of `χ` on `ξ`. The
  proof uses `Lie.characterValue_galoisRepresentation`. It identifies the Galois
  test point of the transported vector with the coefficient change of `ξ`
  (`Lie.affineBaseChangeEquiv_galoisTestPoint`,
  `Lie.affineBaseChangeEquiv_naturality`) and finishes with
  `CoordinateWeights.characterValue_affineMap`.
- `galois_toral T i σ ξ`. For a morphism `i` from `T` to an affine group scheme
  `M` over `F`, the Galois action `Lie.baseChangeGaloisEquiv F K M σ` on the Lie
  algebra of `M_K` takes the image of `ξ` under the extended morphism to the
  image of `torusTangent T σ ξ`.

The module `Langlands.Endoscopy.Weighted.TorusGaloisTransport` has the same
definition and statements for `K` the separable closure of `F`. Here `K` is any
extension, because the split word model needs `K` to be the algebraic closure
of the residue field.

## The roots of a chart given by words

- `chart_root_eq_reflectionWord h a`. Let `C : Facet.Chart W P` be a chart over
  a local field whose root vectors are given by words `w`
  (`h : C.FromWords w`). Then every root `a` of `W` is, in the based datum `D`,
  the reflection word `Facet.InitialExpansion.reflectionWord` of its word
  applied to the root of its starting simple root. The Levi weight map is
  injective, so it suffices to compare weights. By
  `Facet.InitialExpansion.weight_reflectionWord` the weight of the reflection
  word is the product of the simple reflections of the pinning applied to the
  starting simple root. The root vector of `a` is the word of simple lifts
  applied to the starting root vector. So it lies in the weight space of that
  product character (`KostantRootMaps.simpleWord_mem_weightSpace`). A nonzero
  vector lies in only one weight space (`PinnedWord.eq_of_mem_weightSpace`), so
  the weights agree.

## Rational root vectors of split charts

- `splitChart_root_fixed C a P P₀ v v₀ hraw hP hv σ`. Let `C` be a split chart
  over `k`, with `k̄ = AlgebraicClosure k`. Suppose the raw root vector of `C`
  at `a` is `adjoint _ k̄ P v`. Suppose further that the comparison maps send `P`
  to the scalar extension of a point `P₀` over `k`, and `v` to the scalar
  extension of a vector `v₀` over `k`. Then the root vector `C.root a` is fixed
  by every `σ : Gal(k̄/k)`. The proof transports the adjoint action through the
  comparison (`Lie.kernelBaseChangeLinearEquiv_adjoint`). It then uses the
  naturality of the adjoint action (`adjoint_naturality`), which writes the root
  vector as the scalar extension of `adjoint G k P₀ v₀`, and scalar extensions
  are Galois fixed (`Lie.lieKernelMapLinear_base_fixed`).

  This statement is made for the algebraic closure itself, not for an arbitrary
  extension field. That way its terms are elaborated with the same instances on
  `AlgebraicClosure k` as the definition of `Facet.SplitChart.root`, so it
  applies to split charts without unfolding those instances.
