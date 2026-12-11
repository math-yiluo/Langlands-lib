# Splitting the Jacquet integrand into a finite and a complex factor

Let \(K\) be a totally imaginary number field (`IsTotallyComplex K`), `D` restricted product
cocycle data for \(\mathrm{GL}_r(\mathbb A_K)\) over the tame linear levels with coefficient group
\(A\) satisfying \(a^n = 1\) (`hA`), and `j : KPComplexPlaceLiftFamily D` a family of homomorphisms
\(j_v : \mathrm{GL}_r(\mathbb C) \to \widetilde G_v\) that are sections of the local projections
(`hsec`, as in `KPComplexSplittingFactors`). Suppose a function \(f\) on the cover factors as in
`IsKPComplexSectionFactorization D j f G F`:
\[
f\bigl(g \cdot \texttt{kpAdelicComplexLift}\ D\ j\ x\bigr) = G(g) \prod_v F_v(x_v)
\qquad (g \in \texttt{kpFiniteAdelicCover}\ D,\ x \in \textstyle\prod_v \mathrm{GL}_r(\mathbb C)).
\]
This is the factorization \(f = f_{\mathrm f} \otimes \bigotimes_{v \mid \infty} f_v\) used by
Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHES 59, 1984), §II.2, pp. 121–122, to
separate the archimedean Whittaker functions before Corollary II.2.4. This module shows that the
Jacquet integrand of the flat family \(f_\nu\) at \(1\) is a product of a factor depending only on
the archimedean components \(1_\infty \cdot Y\) of the coordinates and a factor depending only on
\(Y - 1_\infty \cdot Y\). The statements are internal steps, not literature statements.

Notation: \(W\) is the index set `permutationInversions r w₀⁻¹` of the coordinates \(Y\) of the
unipotent variable (\(w_0\) = `Fin.revPerm`, the longest permutation), \(S_\infty\) =
`kpArchimedeanPlaces K`, \(1_\infty\) = `kpPlaceSetIdempotent S∞`, acting on \(Y\) coordinatewise,
`kpWeylUnipotentFamily D hA Y` the family \(x_Y\) of canonical local lifts of the unipotent matrix
with coordinates \(Y\), and `p` the projection `kpNumberFieldAdelicProjection D`. A family `xb`
with `D.coverMap xb = σ(w₀)⁻¹` is fixed in the factors below, where \(\sigma\) lifts
\(\mathrm{GL}_r(K)\) to the cover.

## Definitions

- `kpComplexWeylUnipotent Y v`: the complex matrix, at the complex place \(v\), of the upper
  unitriangular matrix with coordinates \(Y\) (`weylInversionMatrix Fin.revPerm Y`).
- `kpFiniteCoverPart hA j xb Z`: the element
  \(\mathrm{coverMap}\bigl((x_b x_Z)|_{S_\infty^c}\bigr) \cdot
  \iota\bigl(\prod_v \text{defect}_v(x_b)\bigr)\) of `kpFiniteAdelicCover D`.
- `kpFiniteJacquetFactor hA j xb G ν ψ Z`: \(G(\texttt{kpFiniteCoverPart}\ Z)\) times the Borel
  height character \(h_\nu\) of \(p\bigl(\mathrm{coverMap}((x_b x_Z)|_{S_\infty^c})\bigr)\) times
  \(\overline\psi\bigl(\sum_i Z_{i,i+1}\bigr)\), the sum of the entries just above the diagonal.
- `kpArchimedeanJacquetFactor j xb F ν ψ Z`: with \(m_v = \text{coordinates}_v(x_b) \cdot
  \texttt{kpComplexWeylUnipotent}\ Z\ v\), the product \(\prod_v F_v(m_v)\) times
  \(h_\nu\bigl(p(\texttt{kpAdelicComplexLift}\ D\ j\ m)\bigr)\) times
  \(\overline\psi\bigl(\sum_i Z_{i,i+1}\bigr)\).

## Results

- `kpComplexCoordinates_mul`: complex coordinates are multiplicative in the family.
- `kpComplexCoordinates_of_eq`, `kpComplexDefect_mul_of_eq` (assuming `hsec`): a family whose
  complex components are \(j_v(g_v)\) has coordinates \(g\), and multiplying by it on the right
  does not change the central defect.
- `kpWeylUnipotentFamily_inr` (assuming `hsec`): the component of \(x_Y\) at a complex place \(v\)
  is \(j_v(\texttt{kpComplexWeylUnipotent}\ Y\ v)\); this is `kpLocalUpperUnipotentLift_inr_apply`.
- `kpComplexWeylUnipotent_smul`: `kpComplexWeylUnipotent` depends only on \(1_\infty \cdot Y\).
- `kpJacquetIntegrand_one_eq_mul`: assume `hOpen`, `hπ` (the local covers are topological groups
  with open lifted levels at almost every place, and local homeomorphic projections), a lift
  \(\sigma\) of \(\mathrm{GL}_r(K)\) (`hσ`), `hsec`, `xb` with `D.coverMap xb = σ(w₀)⁻¹`, and the
  factorization of \(f\) above. Then for every \(\nu\), every character \(\psi\) of
  \(\mathbb A_K\) and every \(Y\),
  \[
  \texttt{kpJacquetIntegrand}(f_\nu)(1, Y) =
  \texttt{kpArchimedeanJacquetFactor}(F)(1_\infty \cdot Y) \cdot
  \texttt{kpFiniteJacquetFactor}(G)(Y - 1_\infty \cdot Y),
  \]
  where `kpJacquetIntegrand` is taken for the canonical unipotent lift family
  `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ` and \(f_\nu\) is
  `flatBorelFamily p f ν`.

## Proof of `kpJacquetIntegrand_one_eq_mul`

By `kpJacquetIntegrand_coverMap` the integrand at \(1\) is \(f_\nu(\mathrm{coverMap}(z))\,
\overline\psi(\sum_i Y_{i,i+1})\) with \(z = x_b x_Y\), and by
`flatBorelFamily_eq_borelIwasawaHeightCharacter` \(f_\nu = h_\nu(p(\cdot))\, f\). Split
\(\mathrm{coverMap}(z) = \mathrm{coverMap}(z|_{S_\infty^c}) \cdot \mathrm{coverMap}(z|_{S_\infty})\)
(`coverMap_restrictIn_mul_restrictIn_compl` and `commute_coverMap_restrictIn_restrictIn_compl`).
By `restrictIn_compl_kpWeylUnipotentFamily`, \(z|_{S_\infty^c}\) depends only on
\(Y - 1_\infty \cdot Y\). By `coverMap_restrictIn_kpArchimedeanPlaces`,
\(\mathrm{coverMap}(z|_{S_\infty}) = \iota(\prod_v \text{defect}_v(z)) \cdot
\texttt{kpAdelicComplexLift}(\text{coordinates}(z))\); the coordinates of \(z\) at \(v\) are
\(\text{coordinates}_v(x_b) \cdot \texttt{kpComplexWeylUnipotent}\ Y\ v\) and its defects are those
of \(x_b\) (`kpWeylUnipotentFamily_inr`, `kpComplexCoordinates_mul`, `kpComplexCoordinates_of_eq`,
`kpComplexDefect_mul_of_eq`). The factorization of \(f\) with
\(g = \texttt{kpFiniteCoverPart}\) gives \(G(g)\prod_v F_v(m_v)\). The height character splits by
`borelIwasawaHeightCharacter_projection_coverMap_eq_mul` (the central element does not change
the projection, `kpNumberFieldAdelicProjection_inl`), and the character splits additively in
\(Y = 1_\infty \cdot Y + (Y - 1_\infty \cdot Y)\) (`weylInversionMatrix_add`,
`simpleRootEntrySum_add`, `AddChar.map_add_eq_mul`). Finally `kpComplexWeylUnipotent_smul`
replaces \(Y\) by \(1_\infty \cdot Y\) in the complex matrices.
