# Vanishing of a cohomology sheaf and of its Weil realization

Module `Langlands.Correspondence.Laumon.CohomologySheafWeilVanishing`. Let `k` be a finite field,
`ℓ` a prime different from the characteristic of `k`, `X` a `k`-scheme (an object of
`Over (Spec k)`) that is locally of finite type, quasi-compact and separated, `K` an object of
`Dᵇc(X)⟦ℚ̄_ℓ⟧` (bounded constructible complexes over the condensed coefficient ring
`Profinite.padicAlgClRingObj ℓ` on the pro-étale site of `X`) and `i` an integer. Write

- `𝓗ⁱK = curveCohomologySheaf ℓ X.left K i` (module
  `Langlands.Correspondence.Laumon.EulerPoincare`) for the `i`-th cohomology sheaf of `K`, an
  `ℓ`-adic sheaf on `X`;
- `H = (WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K)` for the `i`-th
  cohomology sheaf of the Weil realization of `K` (module
  `Langlands.Correspondence.Laumon.FourierRealization`), a Weil sheaf on `X`, that is an
  `ℓ`-adic sheaf on the geometric fibre `X_k̄ = X ×_k k̄` with a Weil descent datum;
- `p : X_k̄ → X` for the projection of the geometric fibre
  (`(X.left ↘ Spec k).geometricFiberProj`).

The module proves that `𝓗ⁱK` vanishes exactly when `H` does, also after pullback along any
morphism of `k`-schemes and in particular on an open of `X`. This is not a numbered result of a
paper. It is the standard fact that pullback along the surjective quasi-compact projection
`p` detects zero sheaves, combined with the description of `H` as `p^* 𝓗ⁱK` with its
canonical Weil structure. It is used for `ClosedStalkVanishingStatement` (module
`Langlands.Correspondence.Laumon.CurvePerverseLissityInputs`), whose proof is in
`Langlands.Correspondence.Laumon.ClosedStalkVanishingProof`.

## Results

- `AlgebraicGeometry.ProEtale.isZero_adicUpperStar_geometricFiberProj_iff f H`: for any field
  `k`, any prime `l`, any scheme `Y` with a morphism `f : Y ⟶ Spec k` and any `l`-adic sheaf `H`
  on `Y`, the pullback of `H` to the geometric fibre `Y_k̄` (along `f.geometricFiberProj`) is
  zero if and only if `H` is zero. Neither finiteness of `k` nor any finiteness of `Y` is
  assumed.
- `weilRealizationHomologySheafCarrierIso k ℓ X K i`: an isomorphism of `ℓ`-adic sheaves on
  `X_k̄` between the underlying sheaf `H.obj.carrier` of `H` and `p^* 𝓗ⁱK`.
- `isZero_homologySheaf_weilRealization_iff k ℓ X K i`: `H` is zero if and only if `𝓗ⁱK` is.
- `isZero_upperStar_homologySheaf_weilRealization_iff k ℓ X K i φ`: let `Y` be a `k`-scheme
  and `φ : Y ⟶ X.left` a morphism of `k`-schemes (the instance `φ.IsOver (Spec k)`, `X.left`
  being a `k`-scheme through `X.hom`). Then the Weil pullback `φ^* H`
  (weil-conjectures' `AlgebraicGeometry.WeilSheaf.upperStar φ`) is zero if and only if the
  `ℓ`-adic pullback `φ^* 𝓗ⁱK` (`(φ)^*ᵃ[ℓ]`) is zero. No finiteness hypothesis on `Y` is needed.
- `isZero_restrict_curveCohomologySheaf_iff k ℓ X K i U`: the same equivalence for the inclusion
  `U.ι : U ⟶ X.left` of an open `U` of `X`, the scheme `U` being a `k`-scheme through
  `U.ι ≫ X.hom` (Mathlib's instance `U.toScheme.CanonicallyOver X.left`): `(U.ι)^* H` is zero
  if and only if the restriction `(U.ι)^* 𝓗ⁱK` of `𝓗ⁱK` to `U` is zero.

## Proofs

**Detection on the geometric fibre.** The projection `p_Y = f.geometricFiberProj : Y_k̄ ⟶ Y` is
the base change of `Spec k̄ ⟶ Spec k`, hence quasi-compact, and it is surjective
(`AlgebraicGeometry.Scheme.Hom.geometricFiberProj_surjective`, weil-conjectures module
`WeilConjectures.AlgebraicGeometry.GeometricFrobenius.Irreducible`). An `ℓ`-adic sheaf whose
pullbacks along a finite quasi-compact jointly surjective family of morphisms vanish is zero
(`AlgebraicGeometry.ProEtale.isZero_of_forall_isZero_adicUpperStar`, module
`WeilConjectures.SixFunctors.ProEtale.Adic.ClosedImmersion`); it is applied to the family with
the single member `p_Y`. The converse holds because the pullback functor preserves zero objects.

**The underlying sheaf of `H`.** `weilRealizationHomologySheafIso k ℓ X K i` (module
`Langlands.Correspondence.Laumon.LisseStalkDimension`) is an isomorphism of pro-étale Weil sheaves
between `H.obj` and `p^* 𝓗ⁱK` with its canonical Weil structure
(`ProEtaleWeilSheaf.geometricFiberPullback`). `weilRealizationHomologySheafCarrierIso` is its
image under the functor forgetting the Weil structure
(`CategoryTheory.Endofunctor.IsoAlgebra.forget`).

**Vanishing on `X`.** A Weil sheaf is zero if and only if its underlying sheaf is
(`AlgebraicGeometry.WeilSheaf.isZero_iff_isZero_carrier`, module
`WeilConjectures.WeilSheaf.Category`). So `H = 0` if and only if `H.obj.carrier ≅ p^* 𝓗ⁱK` is
zero, which by detection on the geometric fibre holds if and only if `𝓗ⁱK = 0`.

**Vanishing after pullback.** By definition of `WeilSheaf.upperStar φ`, the underlying sheaf of
`φ^* H` is `φ̄^* H.obj.carrier`, where `φ̄ = Scheme.Hom.geometricFiberMap φ : Y_k̄ ⟶ X_k̄` is
the base change of `φ`. The square `φ̄ ≫ p_X = p_Y ≫ φ`
(`AlgebraicGeometry.Scheme.Hom.geometricFiberMap_comp_geometricFiberProj`) gives, through
`AlgebraicGeometry.ProEtale.adicUpperStarCompIso`, an isomorphism

`(φ^* H).obj.carrier = φ̄^* H.obj.carrier ≅ φ̄^* p_X^* 𝓗ⁱK ≅ p_Y^* φ^* 𝓗ⁱK`.

Hence `φ^* H = 0` if and only if `p_Y^* φ^* 𝓗ⁱK = 0` (by `isZero_iff_isZero_carrier`), if and
only if `φ^* 𝓗ⁱK = 0` (by detection on the geometric fibre of `Y`).

**Vanishing on an open.** `isZero_restrict_curveCohomologySheaf_iff` repeats this argument with
`φ = U.ι`, rather than specialising `isZero_upperStar_homologySheaf_weilRealization_iff`: that
specialisation elaborates, but Lean's kernel does not finish checking it within its
deterministic time limit, while the direct proof is checked at once.

## Axioms

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for each of the five
declarations of the module. Since `#print axioms` collects the axioms of everything a
declaration uses, the same holds for the declarations used above:
`weilRealizationHomologySheafIso` of the Library and the weil-conjectures declarations
`Scheme.Hom.geometricFiberProj_surjective`, `ProEtale.isZero_of_forall_isZero_adicUpperStar`,
`WeilSheaf.isZero_iff_isZero_carrier`, `Scheme.Hom.geometricFiberMap_comp_geometricFiberProj`,
`ProEtale.adicUpperStarCompIso` and `WeilSheaf.upperStar` (namespace `AlgebraicGeometry`), at
weil-conjectures commit `a25955cde4f85f67bef3149a6efc3efe20c22132`.
