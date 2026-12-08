# Factoring the Jacquet integrand along a set of places

On the number field cover of \(\mathrm{GL}_r(\mathbb A_K)\), the Jacquet integrand
\(Y \mapsto f_\nu\big(\eta\, \sigma(w_0)^{-1} \tilde n(Y)\big)\, \overline{\psi}\big(\sum_i Y_{i,i+1}\big)\)
(`kpJacquetIntegrand`) of a pure tensor \(f\) splits, for a finite set \(S\) of places containing the
archimedean places, into a factor depending only on the components of \(Y\) at the places of
\(S\) and a factor depending only on the components outside \(S\). The second factor does not
depend on \(f\) once the local factors of \(f\) outside \(S\) are known. This is the
factorization of the Whittaker integral into a part over \(S\) and an unramified part in Kazhdan
and Patterson, *Metaplectic forms* (Publ. Math. IHES 59, 1984), §II.2, pp. 119–120; the statements
here are internal steps, and none is a literature statement formalized verbatim.

Notation: `KTheory.NumberFieldPlace K` is the set of places of \(K\); `kpAdeleEval v` is the
component at \(v\) of an adele; `kpNumberFieldIntegralRings v` is \(\mathcal O_v\) at a finite
place and the whole completion at an archimedean place. `D` is restricted product cocycle data
for \(\mathrm{GL}_r(\mathbb A_K)\) over the tame linear levels, with a natural number \(n > 0\)
(`NeZero n`) and a commutative coefficient group \(A\); `hA` is the hypothesis
\(a^n = 1\) for every \(a \in A\), used to construct the canonical local unipotent lifts.
`D.coverMap` is its map from the families of local
cover elements (`D.RestrictedLocalCovers`) to the adelic cover, `D.restrictIn S x` the family equal
to `x` at the places of `S` and to `1` elsewhere, and `kpNumberFieldAdelicProjection D` the
projection to \(\mathrm{GL}_r(\mathbb A_K)\). The coordinates \(Y\) are functions on the positions
`permutationInversions r Fin.revPerm⁻¹` (all pairs \(i < j\)), `weylInversionMatrix Fin.revPerm Y`
is the matrix with these entries above the diagonal and zeros elsewhere, and
`simpleRootEntrySum X` is \(\sum_i X_{i,i+1}\). `kpPlaceSetIdempotent S` is the adele \(1_S\);
`1_S • Y` multiplies every coordinate by \(1_S\). `kpPlaceSetCover D S` is
\(\widetilde G_{\mathbb A}(S)\). `flatBorelFamily p f ν` is \(f_\nu\), the product of \(f\) with the
Borel height character \(h_\nu \circ p\) (`flatBorelFamily_eq_borelIwasawaHeightCharacter`).

## Coordinates

- `GenuineAutomorphic.weylInversionMatrix_add`: the Weyl inversion matrix is additive in the coordinates.
- `weylInversionMatrix_apply_coe`: its entry at an inversion position \(q\) is the coordinate
  \(Y_q\).
- `simpleRootEntrySum_add`: `simpleRootEntrySum` is additive.

## Definitions

- `kpWeylUnipotentFamily D hA Y`: the family \(x_Y\) of the canonical local lifts of the local
  matrices of the upper unitriangular matrix with coordinates \(Y\)
  (`kpUnipotentLocalFamily D hA (borelMatrixUpperUnipotent (weylInversionMatrix Fin.revPerm Y))`).
  By `borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily`, its image under `D.coverMap` is the
  lift \(\tilde n(Y)\) of the canonical unipotent lift family.
- `kpAwayWhittakerFactor D hA Φ S ν ψ a Z`: for a family of local functions `Φ`, the product of
  \(\prod_{v \notin S} \Phi_v(y_v)\) (a `finprod` over the complement of `S`), the Borel height
  character \(h_\nu\) of the projection of `D.coverMap y`, and
  \(\overline{\psi}(\sum_i Z_{i,i+1})\) (that is, \(\psi\) of minus this sum), where
  `y = D.restrictIn Sᶜ a * kpWeylUnipotentFamily D hA Z`.

## Results

- `restrictIn_kpWeylUnipotentFamily`, `restrictIn_compl_kpWeylUnipotentFamily`: the restriction
  of \(x_Y\) to `S` is \(x_{1_S Y}\), and its restriction to the complement of `S` is
  \(x_{Y - 1_S Y}\).
- `restrictIn_restrictIn_mul`, `restrictIn_compl_restrictIn_mul`: the restriction to `S` of
  `D.restrictIn S x * b` is that of `x * b`, and its restriction to the complement of `S` is that
  of `b`; `kpAwayWhittakerFactor_restrictIn_mul`: hence `kpAwayWhittakerFactor` at
  `D.restrictIn S x * b` equals its value at `b`.
- `coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff`: if every place outside `S` is tame,
  \(\tilde n(Y) = \) `D.coverMap (kpWeylUnipotentFamily D hA Y)` lies in
  \(\widetilde G_{\mathbb A}(S)\) exactly when every coordinate of \(Y\) has integral component at
  every place outside `S` (from `coverMap_kpUnipotentLocalFamily_mem_kpPlaceSetCover_iff`).
- `kpAdeleEval_sub_kpPlaceSetIdempotent_smul_of_notMem`: outside `S`, the coordinates of
  \(Y - 1_S Y\) have the same components as those of \(Y\);
  `coverMap_kpWeylUnipotentFamily_sub_mem_kpPlaceSetCover_iff`: so \(\tilde n(Y - 1_S Y)\) lies in
  \(\widetilde G_{\mathbb A}(S)\) exactly when \(\tilde n(Y)\) does.
- `flatBorelFamily_coverMap_mul_kpWeylUnipotentFamily`: let `S` be a finite set of places
  containing every archimedean place, and \(f\) a function on the cover with
  \(f(\)`D.coverMap x`\() = \prod_v F_v(x_v)\) for every family `x`, where \(F_v = 1\) on the lifted
  level for \(v \notin S\) and \(F_v = \Phi_v\) for \(v \notin S\). Then for every family \(a\) and
  coordinates \(Y\),
  \[
  f_\nu\big(\mathrm{coverMap}(a\, x_Y)\big)\, \overline{\psi}(s(Y))
    = \Big[f_\nu\big(\mathrm{coverMap}(a_S\, x_{1_S Y})\big)\, \overline{\psi}(s(1_S Y))\Big]
      \cdot \texttt{kpAwayWhittakerFactor}\ \ldots\ a\ (Y - 1_S Y),
  \]
  with \(a_S\) = `D.restrictIn S a` and \(s(Y) = \sum_i Y_{i,i+1}\) of the Weyl inversion matrix.
  Proof: the restrictions of \(a\,x_Y\) to `S` and to its complement are \(a_S x_{1_S Y}\) and
  \(a^S x_{Y - 1_S Y}\); the product \(\prod_v F_v\) splits into the product over `S`, which is
  \(f\) at the restriction to `S` (`finprod_restrictIn`), and the product over the complement,
  where \(F_v = \Phi_v\); the Borel height splits by
  `borelIwasawaHeightCharacter_projection_coverMap_eq_mul`; and \(\psi\) is additive, with
  \(Y = 1_S Y + (Y - 1_S Y)\).
- `kpJacquetIntegrand_coverMap`: if `D.coverMap xb` is \(\sigma(w_0)^{-1}\), then the Jacquet
  integrand of \(f\) at `D.coverMap x` and \(Y\), for the canonical unipotent lift family
  `kpNumberFieldUnipotentLiftFamily`, is \(f(\)`D.coverMap (x * xb * x_Y)`\()\,\overline{\psi}(s(Y))\).
