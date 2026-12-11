# Complex splittings of the number field cover

Let \(K\) be a number field, `D` restricted product cocycle data for \(\mathrm{GL}_r(\mathbb A_K)\)
over the tame linear levels (coefficient group \(A\), degree \(n > 0\)), and
`j : KPComplexPlaceLiftFamily D` a family of homomorphisms
\(j_v : \mathrm{GL}_r(\mathbb C) \to \widetilde G_v\) into the local covers at the complex places.
The hypothesis `hsec` used below says that each \(j_v\) is a section of the local projection after
the identification `kpComplexPlaceLinearEquiv` of \(\mathrm{GL}_r(K_v)\) with
\(\mathrm{GL}_r(\mathbb C)\); it is the second half of `IsKPComplexPlaceSplitting`.
`kpAdelicComplexLift D j x` (from `KPFiniteWhittakerContinuationStatement`) is the product of the
local embeddings of the \(j_v(x_v)\), and `kpFiniteAdelicCover D` is the subgroup of the cover
whose projection to \(\mathrm{GL}_r(\mathbb A_K)\) is trivial at the archimedean places.
`kpArchimedeanPlaces K` (from `KPIntertwiningPlaceSplit`) is the finite set of archimedean places,
written \(S_\infty\) below.

This module relates the complex lift to the families of local cover elements
(`D.RestrictedLocalCovers`), whose image in the adelic cover is `D.coverMap`. It supplies the
algebra used, over a totally imaginary field, to separate the complex places in the factorization
\(f = f_{\mathrm f} \otimes \bigotimes_{v \mid \infty} f_v\) of Kazhdan and Patterson,
*Metaplectic forms* (Publ. Math. IHES 59, 1984), §II.2, pp. 121–122, before Corollary II.2.4.
The statements are internal steps, not literature statements.

## Definitions

- `kpComplexLiftComponent D j x` and `kpComplexLiftFamily D j x`: the family with component
  \(j_v(x_v)\) at the complex place \(v\) and \(1\) at the finite places; `kpComplexLiftFamily` is
  a monoid homomorphism from \(\prod_v \mathrm{GL}_r(\mathbb C)\) to the families.
- `kpComplexCoordinates D y v`: the complex matrix of the projection of the component of the
  family \(y\) at the complex place \(v\).
- `kpComplexDefect D j y v`: the element of \(A\) by which the component \(y_v\) differs from
  \(j_v\) of its complex coordinate, namely the central part of \(y_v \, j_v(\cdot)^{-1}\).

## Results

- `inr_mem_kpArchimedeanPlaces`, `inl_notMem_kpArchimedeanPlaces`: complex places belong to
  \(S_\infty\), finite places do not.
- `kpComplexLiftFamily_inl`, `kpComplexLiftFamily_inr`: the components of the family.
- `coverMap_kpComplexLiftFamily`, `coverMap_kpComplexLiftFamily_apply`:
  `D.coverMap` of `kpComplexLiftFamily D j x` is `kpAdelicComplexLift D j x`. Both sides are
  homomorphisms on \(\prod_v \mathrm{GL}_r(\mathbb C)\) agreeing on each factor, by
  `MonoidHom.noncommPiCoprod` and the factorization of `D.coverMap` of a single-place family.
- `mem_kpFiniteAdelicCover_of_eval`: an element whose projection has trivial components at all
  archimedean places lies in `kpFiniteAdelicCover D`.
- `coverMap_restrictIn_compl_mem_kpFiniteAdelicCover`: the image of the restriction of any family
  to the places outside \(S_\infty\) lies in `kpFiniteAdelicCover D`.
- `inl_mem_kpFiniteAdelicCover`: central elements \(\iota(a)\), \(a \in A\), lie in it.
- `projection_kpComplexSplitting` (assuming `hsec`): \(j_v(\text{coordinates}_v(y))\) and
  \(y_v\) have the same projection.
- `inl_kpComplexDefect_mul` (assuming `hsec`): \(\iota_v(\text{defect}_v(y)) \cdot
  j_v(\text{coordinates}_v(y)) = y_v\).
- `coverMap_restrictIn_kpArchimedeanPlaces` (assuming `hsec`): for every family \(y\),
  \[
  \mathrm{coverMap}(y|_{S_\infty}) = \iota\Bigl(\prod_v \text{defect}_v(y)\Bigr) \cdot
  \texttt{kpAdelicComplexLift}\ D\ j\ (\text{coordinates}(y)).
  \]
- `kpLocalUpperUnipotentLift_inr_apply` (assuming \(a^n = 1\) on \(A\) and `hsec`): at a complex
  place the canonical lift `kpLocalUpperUnipotentLift` of the upper unitriangular group is
  \(u \mapsto j_v(u)\).

## Proofs

For `coverMap_restrictIn_kpArchimedeanPlaces`, let \(w = y|_{S_\infty} \cdot
\texttt{kpComplexLiftFamily}(\text{coordinates}(y))^{-1}\). Its component at a complex place
\(v\) is \(y_v\, j_v(\text{coordinates}_v(y))^{-1}\), which has trivial projection by
`projection_kpComplexSplitting` and central part \(\text{defect}_v(y)\) by definition; its
components at the finite places are \(1\). Then `RestrictedProductCocycleData.coverMap_left` and
`coverMap_right_apply` compute `D.coverMap w`: it has trivial projection, and its central part is
a finite product (`finprod_eq_prod_of_mulSupport_subset`) equal to
\(\prod_v \text{defect}_v(y)\). Multiplying back by `coverMap_kpComplexLiftFamily_apply` gives the
formula. For the
unipotent lift, both `kpLocalUpperUnipotentLift D hA (.inr v)` and the restriction of \(j_v\) to
the upper unitriangular group are homomorphic lifts of the projection; the uniqueness part of
`glUpperUnipotentSplitting` (every unitriangular matrix over a field of characteristic zero is an
\(n\)-th power, and the kernel of the projection is central of exponent \(n\)) identifies them.
