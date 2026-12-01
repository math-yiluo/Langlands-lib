# Specialization of a cohomology sheaf without punctual subsheaves

Module `Langlands.Correspondence.Laumon.PunctualFreeSpecialization`, namespace
`Langlands.Henniart.Laumon`. It proves

- `punctualFreeSpecialization : PunctualFreeSpecializationStatement`

(statement in `Langlands.Correspondence.Laumon.CurvePerverseLissityInputs`; Laumon 1987,
Lemme (2.2.1.1), p. 155, whose proof takes the absence of punctually supported sections of the
cohomology sheaf `𝓗⁻¹` of a perverse sheaf from [B-B-D] §4.0, (4.0.1)–(4.0.2), pp. 101–102;
here that absence is the hypothesis on `H`). Let `X` be a smooth separated integral curve of
finite type over a finite field `k`, `ℓ` a prime invertible in `k`, `K` a bounded constructible
complex on `X` and `i` an integer. Let `H` be the `i`-th cohomology sheaf of the Weil realization
of `K` and `F = 𝓗ⁱK` (`curveCohomologySheaf`). Assume that every Weil subsheaf of `H` with finite
support is zero. Then at every closed point `z` the stalk dimension `dim H_z̄`
(`stalkDimension`) is at most the generic rank of `F` (the dimension of `genericStalk`), and if
the two agree then `F` is lisse on an open neighbourhood of `z`.

The proof reduces to the general statement on Weil sheaves of
`Langlands.Correspondence.Laumon.PunctualFreeDirectImage`. It uses that `H` is, as a pro-étale
Weil sheaf, the pullback `p^* F` of `F` along the geometric fibre projection `p : X_k̄ ⟶ X`
(`weilRealizationHomologySheafIso`, module `LisseStalkDimension`), to pass between lissity of `F`
and of `H`, and between the stalks of `H` and those of `F`.

## Weil sheaves realizing an `ℓ`-adic sheaf

Let `C` be a scheme over `k`, `F` an `ℓ`-adic sheaf on `C` and `H` a Weil sheaf on `C` with an
isomorphism `e : H.obj ≅ ProEtaleWeilSheaf.geometricFiberPullback k ℓ C F` (the pullback of `F`
to `C_k̄` with its canonical Weil structure). Let `φ : Y ⟶ C` be a morphism over `k`.

- `upperStarCarrierIsoOfIso`: the underlying sheaf of `φ^* H` is isomorphic to the pullback of
  `φ^* F` along the geometric fibre projection of `Y`. Pull `e` back along `φ_k̄`, and use that
  `φ_k̄ ≫ p_C = p_Y ≫ φ` (`Scheme.Hom.geometricFiberMap_comp_geometricFiberProj`).
- `isLisse_upperStar_of_isAdicLisseSheaf`: if `φ^* F` is lisse, so is `φ^* H` (pullback of a
  lisse sheaf, `IsAdicLisseSheaf.upperStar`).
- `isAdicLisseSheaf_upperStar_of_isLisse`: conversely, if `φ^* H` is lisse, so is `φ^* F`. The
  pullback of `φ^* F` along `p_Y` is lisse. `p_Y` is weakly étale and quasi-compact and
  surjective, so `{p_Y}` is a covering of the pro-étale site
  (`Scheme.Hom.singleton_mem_propQCPrecoverage`), and lissity descends along coverings
  (`ProEtale.IsAdicLisseSheaf.of_cover`).
- `finrank_stalk_eq_finrank_geometricStalkFunctor_of_iso`: for a closed point `x`, the stalk of
  `H` at `x` has the dimension of the geometric stalk of `F` at the composite of the geometric
  point of `C_k̄` over `x` with `p_C` (`finrank_geometricStalkFunctor_comp` and `e`).
- `isAdicLisseSheaf_opensRange_ι`: if the pullback of an `ℓ`-adic sheaf along an open immersion
  `ι` is lisse, so is its restriction to the open image of `ι` (`ι` factors through the inclusion
  of its image by an isomorphism, `Scheme.Hom.isoOpensRange_inv_comp`).

## The curve

Let `C` be a smooth integral curve over `k`, locally of finite type, `F` and `H` as above, and
assume every Weil subsheaf of `H` with finite support is zero.

- `finrank_stalk_le_genericStalk_of_isAdicLisseSheaf`: let `j : U ⟶ C` be a nonempty
  quasi-compact open over `k` with `j^* F` lisse and only finitely many closed points of `C`
  outside it. Then for every closed point `z`, `dim H_z ≤ dim genericStalk F`, and in case of
  equality there is an open `W ∋ z` of `C` with `F|_W` lisse.

  Proof. `j^* H` is lisse (`isLisse_upperStar_of_isAdicLisseSheaf`), and the unit
  `H ⟶ j_* j^* H` is a monomorphism (`mono_upperStarLowerStarAdjunction_unit_app`, used in its
  existential form `exists_mono_directImage_upperStar`). So
  `exists_finrank_stalk_le_of_mono_directImage` gives a closed point `y` of `U` with
  `dim H_z ≤ dim (j^* H)_y`, and, in case of equality, an open immersion `ι` whose image contains
  `z` with `ι^* H` lisse. Further `dim (j^* H)_y = dim genericStalk F`. The left side is the stalk
  of `H` at `j(y)` (`finrank_stalk_upperStar`), hence a geometric stalk of `F` at a point over
  `j(y)` (`finrank_stalk_eq_finrank_geometricStalkFunctor_of_iso`). The right side is the stalk of
  `F` at the generic geometric point (`genericStalk_finrank_eq`), whose image is the generic point,
  which lies in the open image of `j` (`genericGeometricPoint_base`). `F` is lisse on that
  irreducible open (`isAdicLisseSheaf_opensRange_ι`), so the two geometric stalks have the same
  dimension (`finrank_geometricStalkFunctor_eq_of_isAdicLisseSheaf`). For the second clause,
  `ι^* F` is lisse by `isAdicLisseSheaf_upperStar_of_isLisse`, and `W` is the image of `ι`.
- `finrank_stalk_le_genericStalk_of_isAdicConstructibleSheaf`: if moreover `C` is quasi-compact
  over `k` and `F` is constructible, the same conclusion holds with no lisse open given. `C` is a
  Noetherian space and its generic point is the generic point of its only irreducible component,
  so `F` is lisse on an open neighbourhood `V` of it
  (`ProEtale.IsAdicConstructibleSheaf.exists_opens_isAdicLisseSheaf'`). `C` has dimension at most
  one (`topologicalKrullDim_le_of_smoothOfRelativeDimension`), so the complement of the nonempty
  open `V` is finite (`IsOpen.finite_compl_of_topologicalKrullDim_le_one`), and the previous
  item applies to `V ⟶ C`.

## The statement

- `punctualFreeSpecialization`: for `X`, `K` and `i` as in the statement, apply
  `finrank_stalk_le_genericStalk_of_isAdicConstructibleSheaf` to `C = X.left`,
  `F = curveCohomologySheaf ℓ X.left K i` (constructible by
  `isAdicConstructibleSheaf_curveCohomologySheaf`, `X.left` being a Noetherian space), `H` the
  `i`-th cohomology sheaf of the Weil realization of `K` and
  `e = weilRealizationHomologySheafIso k ℓ X K i`. `stalkDimension k ℓ X K i z` is by
  definition the dimension of the stalk of `H` at `z`.
