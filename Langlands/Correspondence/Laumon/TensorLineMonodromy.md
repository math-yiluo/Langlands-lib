# Tensoring with a lisse line: monodromy at `∞` and Swan conductors

Module `Langlands.Correspondence.Laumon.TensorLineMonodromy`.

Two facts about tensoring an `ℓ`-adic sheaf with a lisse sheaf of rank one, both used by
G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), proof of Proposition (2.3.1.1), pp. 158–159:

* the local monodromy of a tensor product is the tensor product of the local monodromies;
* tensoring with a line whose local monodromy at a point is unramified does not change the Swan
  conductor at that point.

## Representations

In the namespace `Langlands.FiniteRepresentation`:

* `restrictTprodEquiv φ A B`: for a monoid homomorphism `φ : H →* G` and representations `A`, `B`
  of `G`, the restriction along `φ` of `A ⊗ B` is equivalent to the tensor product of the
  restrictions. The underlying linear map is the identity.
* `representation_apply_eq_determinantCharacter_smul`: a representation `B` of rank one of a
  group `G` acts by its determinant character, `B(g) v = det B(g) • v`. The proof uses
  `LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one`: an endomorphism of a line is a scalar `c`,
  and its determinant is `c`.
* `tprodLineEquiv A B χ hB hχ`: if `B` has rank one and `G` acts on `B` by the character `χ`, then
  `A ⊗ B` is equivalent to the twist `twist χ A`. The linear equivalence is
  `A ⊗ B ≅ A ⊗ E ≅ A` given by a choice of basis of `B`.

## Monodromy of a tensor product over a field

`K` is a field with separable closure `Ω`, and `fieldMonodromyRepresentation ℓ K Ω G` is the
representation of `Gal(Ω/K)` on the stalk of a lisse sheaf `G` on `Spec K`.

* `fieldMonodromyTensorEquiv G H`: the monodromy of the lisse tensor product
  `fieldLisseTensor ℓ G H` (module `FieldMonodromyTwist`) is equivalent to the tensor product of
  the monodromies of `G` and `H`. The equivalence is the stalk comparison map
  `fieldTensorStalkMap`, which is bijective (`fieldTensorStalkMap_bijective`) and commutes with
  the Galois action (`fieldTensorStalkMap_fieldMonodromy`), both in module `FieldMonodromyLadic`.
* `lisseIsoFieldLisseTensor`: a lisse sheaf `T` whose underlying `ℓ`-adic sheaf is isomorphic to
  the monoidal tensor product `G ⊗ H` is isomorphic to `fieldLisseTensor ℓ G H`. The monoidal
  tensor product of `ℓ`-adic sheaves and the tensor product used by `fieldLisseTensor` are
  compared by `ordinaryTensorBifunctorIso` (weil-conjectures, module
  `WeilConjectures.SixFunctors.ProEtale.Adic.AdicUpperStarKFlat`).
* `fieldMonodromyEquivTprodOfIso`: under the same hypothesis, the monodromy of `T` is equivalent
  to the tensor product of the monodromies of `G` and `H`.

## Local monodromy at `∞`

`k` is a finite field, `ℓ ≠ char k`, and `infinityMonodromy k ℓ K n` is the local monodromy at
`∞` of `𝓗ⁿK` for a complex `K` on the affine line `A = (fourierLine k).left` (module
`FourierRanks`).

* `infinityMonodromy_eq_restrict`: `infinityMonodromy k ℓ K n` is the restriction along
  `completionRestriction k` of the monodromy of the pullback of `𝓗ⁿK` to the punctured henselian
  trait at `∞`. This pullback is lisse by `infinityEndLisse`. The equation holds by unfolding the
  definition of `infinityMonodromy`.
* `infinityMonodromy_equiv_tprod_of_iso`: for complexes `K`, `K'`, `L` on `A` and an isomorphism
  `𝓗ⁿK' ≅ 𝓗ⁿK ⊗ 𝓗⁰L` of `ℓ`-adic sheaves, `infinityMonodromy k ℓ K' n` is equivalent to the
  tensor product of `infinityMonodromy k ℓ K n` and `infinityMonodromy k ℓ L 0`.

  Proof: pullback of `ℓ`-adic sheaves along the punctured trait at `∞` is monoidal
  (`adicUpperStarMonoidalOfCondensed`, weil-conjectures, module
  `WeilConjectures.SixFunctors.ProEtale.Adic.AdicProjectionFormula`). So the isomorphism pulls
  back to an isomorphism of the pulled-back sheaves on the trait. Then
  `fieldMonodromyEquivTprodOfIso` applies, and `restrictTprodEquiv` moves the restriction along
  `completionRestriction k` inside the tensor product.

## Swan conductors

`ladicSwan f V` is the Swan conductor of a representation `V` of a group `H`, which acts on a
separable closure `Ω` of a nonarchimedean local field through `f : H →* Gal(Ω/K)` (module
`LocalTermsSwan`).

* `ladicSwan_tprod_line`: if `B` has rank one and every `h` with `f h` in the wild inertia
  subgroup acts trivially on `B`, then `ladicSwan f (A ⊗ B) = ladicSwan f A`.

  Proof: `B` acts by its determinant character `χ`
  (`representation_apply_eq_determinantCharacter_smul`). So `A ⊗ B ≃ twist χ A`
  (`tprodLineEquiv`), and equivalent representations have the same Swan conductor
  (`ladicSwan_eq_of_equiv`). The character `χ` is trivial on wild inertia because `B` is, and a
  twist by such a character does not change the Swan conductor (`ladicSwan_twist`, module
  `SlopeInvariance`).

On an integral scheme `C` with a place `Q` above an affine open `W`, `boundaryMonodromy C U ℓ W H Q`
is the local monodromy at `Q` of a lisse sheaf `H` on a nonempty open `U`, a representation of the
decomposition group. `completionSwan U ℓ F D` is the Swan conductor of the boundary monodromy of
`F` for a completion datum `D` at `Q` (module `EulerPoincare`).

* `completionSwan_eq_of_iso_tensor_line`: let `F`, `G`, `H` be lisse sheaves on `U` with
  `G ≅ F ⊗ H`. Assume the local monodromy of `H` at `Q` has rank one and is unramified: every
  element of the decomposition group whose image in the absolute Galois group of the function
  field of `C` lies in the inertia group of `Q` acts trivially. Then
  `completionSwan U ℓ G D = completionSwan U ℓ F D`.

  Proof: pull `G ≅ F ⊗ H` back along the henselian point at `Q` (pullback is monoidal), apply
  `fieldMonodromyEquivTprodOfIso`, and then `ladicSwan_tprod_line`. Wild inertia lies in inertia
  (`localWildInertia_le_absoluteInertia`), and `D` carries the inertia of the completion into the
  inertia group of `Q` (`PlaceCompletionDatum.restrictScalars_mem_inertia`).

## Swan terms on a curve

`C` is an integral scheme, smooth of relative dimension `1` over a finite field `k` in which `ℓ`
is invertible. `sheafSwan C ℓ F z` is the Swan conductor `sw_z(F)` of an `ℓ`-adic sheaf `F` at
`z`, and `localSwanTerm C ℓ K z = Σᵢ (-1)ⁱ sw_z(𝓗ⁱK)` (module `EulerPoincare`). A *lisse
sheaf of rank one* below is an `ℓ`-adic sheaf `𝓛` on `C` with `IsAdicLisseSheaf 𝓛` whose stalk
`(geometricStalkFunctor ℓ s).obj 𝓛` has dimension `1` at every point `s : Spec K ⟶ C` with `K`
algebraically closed.

* `sheafSwan_eq_of_iso_tensor_line`: let `𝓛` be a lisse sheaf of rank one on `C`, `F` an
  `ℓ`-adic sheaf that is lisse on a nonempty open `U`, and `G ≅ F ⊗ 𝓛`. Then
  `sheafSwan C ℓ G z = sheafSwan C ℓ F z` at every closed point `z`.

  Proof: restrict `G ≅ F ⊗ 𝓛` to `U`. There `G` is lisse, as a tensor product of lisse sheaves
  (`IsAdicLisseSheaf.tensorLeft`, module `Langlands.Sheaf.LisseTensorStalk`). So both sides are `lissePointSwan` on `U`
  (`sheafSwan_eq_lissePointSwan`). If `z` has no completion choice, both sides are `0` by
  definition. Otherwise `completionSwan_eq_of_iso_tensor_line` applies to the chosen datum:
  * The local monodromy of `𝓛|_U` has the rank of the generic monodromy
    (`boundaryMonodromyRestrictionEquiv`, `finrank_genericMonodromy`), which is the dimension of a
    geometric stalk of `𝓛`, that is `1`.
  * The local monodromy of `𝓛|_U` at the place is that of `𝓛` on all of `C`: the two henselian
    points are compatible, so `adicUpperStarCompIso` (weil-conjectures) compares the pullbacks. Since `𝓛` is lisse on
    `C` and `z` is a closed point of `C`, inertia at `z` acts trivially
    (`genericMonodromy_eq_one_of_mem_inertia`, module `UnramifiedCompletionSwan`, with
    `boundaryStalkInertia`, module `BoundaryMonodromyProof`).
* `localSwanTerm_eq_of_iso_tensor_line`: let `C` also be a Noetherian space, `𝓛` a lisse sheaf
  of rank one on `C`, and `K`, `K'` bounded constructible complexes with
  `𝓗ⁱK' ≅ 𝓗ⁱK ⊗ 𝓛` for every `i`. Then `localSwanTerm C ℓ K' z = localSwanTerm C ℓ K z` at
  every closed point `z`.

  Proof: one nonempty open `U` makes all `𝓗ⁱK` lisse
  (`exists_isAdicLisseSheaf_curveCohomologySheaf`, module `LocalTermsBounds`). Then apply
  `sheafSwan_eq_of_iso_tensor_line` term by term in the alternating sum.
