# Splitting along a set of places

For a set \(S\) of places of a number field \(K\), the idempotent adele \(1_S\) (equal to \(1\) at the
places of \(S\) and to \(0\) elsewhere) splits an adelic matrix \(g \in \mathrm{GL}_r(\mathbb A_K)\) into
the two restrictions
\[
R_S\,g = 1_S\,g + (1 - 1_S)\,1, \qquad R^S g = (1 - 1_S)\,g + 1_S\,1,
\]
the matrices equal to \(g\) at the places of \(S\) (respectively outside \(S\)) and to \(1\) at the
other places (`idempotentRestrict`, from `Langlands.Global.AdelicGLIdempotentSplit`). This module
identifies these restrictions place by place, relates them to the restriction of families of local
cover elements on the number field cover, and splits the Borel height character along \(S\). These
are the steps that separate the contribution of the places of \(S\) from the unramified places
outside \(S\) in Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHES 59, 1984),
§II.2, pp. 119–120.

Notation: `KTheory.NumberFieldPlace K` is the set of places of \(K\) (finite places `Sum.inl`,
archimedean places `Sum.inr`); `kpAdeleEval v` is the component at \(v\) of an adele and
`kpAdelicGLEval r v` the local matrix at \(v\) of an adelic matrix; `D` is a restricted product cover
of \(\mathrm{GL}_r(\mathbb A_K)\) (`RestrictedProductCocycleData` over the tame levels), `D.coverMap`
the map from families of local cover elements to the adelic cover, `D.restrictIn S x` the family
equal to `x` at the places of `S` and to `1` elsewhere (`PlaceSetRestriction`), and
`kpNumberFieldAdelicProjection D` the projection of the adelic cover to \(\mathrm{GL}_r(\mathbb A_K)\).
`borelIwasawaHeightCharacter ν g` is \(\exp \sum_i \nu_i \log \lVert t_i \rVert\), where
\(\lVert t_i \rVert\) is the idele norm of the \(i\)-th diagonal entry of an Iwasawa decomposition
\(g = bk\) (`iwasawaNorm`).

## Definitions

- `kpPlaceSetIndicator S`: the element of the restricted product of the completions with
  component \(1\) at the places of `S` and \(0\) at the other places.
- `kpPlaceSetIdempotent S`: the adele \(1_S\), the image of `kpPlaceSetIndicator S` under the
  identification `kpNumberFieldAdeleEquiv` of the restricted product with `Adeles K`.

## Results

- `kpAdeleEval_kpPlaceSetIdempotent_of_mem`, `kpAdeleEval_kpPlaceSetIdempotent_of_notMem`: the
  component of \(1_S\) at \(v\) is \(1\) for \(v \in S\) and \(0\) for \(v \notin S\);
  `kpAdeleEval_one_sub_kpPlaceSetIdempotent_of_mem`, `..._of_notMem`: the components of
  \(1 - 1_S\).
- `kpPlaceSetIdempotent_mul_self`: \(1_S^2 = 1_S\).
- `kpPlaceSetIdempotent_fst`: if `S` contains every archimedean place, the archimedean part of
  \(1_S\) is \(1\).
- `kpPlaceSetIdempotent_snd_mem`: the finite part of \(1_S\) lies in \(\hat{\mathcal O}_K\)
  (`FiniteAdelicGL.integralAdeles K`); each of its components is idempotent in a field, hence
  \(0\) or \(1\).
- `kpAdelicGLEval_idempotentRestrict_of_eval_eq_one`,
  `kpAdelicGLEval_idempotentRestrict_of_eval_eq_zero`: for an idempotent adele \(E\), the local
  matrix at \(v\) of the restriction of \(g\) along \(E\) is the local matrix of \(g\) if the
  component of \(E\) at \(v\) is \(1\), and is \(1\) if it is \(0\).
- `kpAdelicGLEval_projection_coverMap`: the local matrix at \(v\) of the projection of
  `D.coverMap x` is the projection of the component `x v`.
- `projection_coverMap_restrictIn`: the projection of `D.coverMap (D.restrictIn S x)` is
  \(R_S\) of the projection of `D.coverMap x`; `projection_coverMap_restrictIn_compl`: the
  projection of `D.coverMap (D.restrictIn Sᶜ x)` is \(R^S\) of it. Both are checked at every place.
- `borelIwasawaHeightCharacter_eq_mul_idempotentRestrict`: for an idempotent adele \(E\) with
  archimedean part \(1\) and integral finite part, the height character of \(g\) is the product of
  its values at the restrictions of \(g\) along \(E\) and along \(1 - E\). This follows from the
  factorization of the Iwasawa norms `iwasawaNorm_eq_mul_idempotentRestrict` by taking logarithms.
- `borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact`: the height character is \(1\) on
  the standard maximal compact subgroup (an Iwasawa decomposition of \(k\) is \(1 \cdot k\)).
- `borelIwasawaHeightCharacter_eq_mul_kpPlaceSetIdempotent`: the case \(E = 1_S\), for `S`
  containing the archimedean places.
- `borelIwasawaHeightCharacter_projection_coverMap_eq_mul`: on the number field cover, for `S`
  containing the archimedean places, the height of the projection of `D.coverMap x` is the product
  of the heights of the projections of `D.coverMap (D.restrictIn S x)` and
  `D.coverMap (D.restrictIn Sᶜ x)`.
