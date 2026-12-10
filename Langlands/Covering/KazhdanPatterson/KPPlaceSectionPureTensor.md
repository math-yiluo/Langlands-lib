# Replacing one local factor of a pure tensor

Let `D : RestrictedProductCocycleData K A` be restricted product cocycle data: local covers
\(E_j\) (the extensions of `D.localCocycle j`), the restricted product
`D.RestrictedLocalCovers` of the \(E_j\) with respect to the lifted levels `D.liftedLevel j`, and
the group homomorphism `D.coverMap` from this restricted product onto the adelic cover \(E\) (the
extension of `D.cocycle`). For an index \(i\), a function \(F\) on \(E\), a point \(x_0 \in E_i\)
and a function \(S\) on \(E_i\), the module `KPPlaceSplitSections` defines the *place section*
`D.placeSection i F x₀ S`: writing \(g = y \cdot j_i(k)\) with \(y\) in the centralizer
`D.localCommutant i` of the image of the local embedding \(j_i\) = `D.localEmbedding i`, its value
is \(F(y\, j_i(x_0))\, S(k)\). When \(F\) and \(S\) transform in the same way under the centre of
\(E_i\) (`D.IsCentrallyCompatible i F S`), this value does not depend on the splitting
(`placeSection_mul_localEmbedding_eq`).

This module computes place sections of pure tensors. Kazhdan and Patterson (*Metaplectic forms*,
Publ. Math. IHES 59 (1984)) write the functions \(f_*\) of \(\mathcal F_*(\omega_*)\) as finite
sums of pure tensors \(\otimes_v f_{*,v}\) of local principal-series vectors (§II.1, printed
p. 109, PDF p. 76), and in §II.2 (printed p. 118, PDF p. 85) they regard this space as the
restricted tensor product \(\otimes_v V(\omega'_v)\); the proof of Theorem II.2.1 there refers
directly to Theorem II.1.4. Replacing the local factor of a pure tensor at one place is an
operation in that restricted tensor product. The place-section calculation through the local
commutant `D.localCommutant i` is this module's realization of that operation on functions on the
adelic cover; it is not a construction of the source.

## Results

All results are in the namespace `RestrictedProductCocycleData`.

- `mulSupport_finite_of_eq_one D hS₀ hΦ x`: let \(S_0\) be a finite set of indices and
  \(\Phi_j : E_j \to \mathbb C\) functions with \(\Phi_j = 1\) on the lifted level at every
  \(j \notin S_0\). Then for every family \(x\) in the restricted product the function
  \(j \mapsto \Phi_j(x_j)\) has finite multiplicative support, so \(\prod_j \Phi_j(x_j)\) is a
  finite product.
- `coverMap_mem_localCommutant_of_eq_one D hx`: if a family \(x\) has \(x_i = 1\), then
  `D.coverMap x` lies in `D.localCommutant i`.
- `placeSection_coverMap_eq_finprod hS₀ hΦ hF hFS b x`: with \(\Phi\) and \(S_0\) as above, let
  \(F\) satisfy \(F(\mathrm{coverMap}(x)) = \prod^{f}_j \Phi_j(x_j)\) for all families \(x\)
  (`hF`), and let \(F\) and \(S\) be centrally compatible at \(i\) (`hFS`). Then for all families
  \(b, x\)
  \[
    \mathrm{placeSection}\ i\ F\ (b_i)\ S\ (\mathrm{coverMap}(x))
      = \Phi_i(b_i) \cdot \prod^{f}_j \Phi'_j(x_j),
  \]
  where \(\Phi' = \) `Function.update Φ i S` is the family \(\Phi\) with the factor at \(i\)
  replaced by \(S\). Here \(\prod^f\) is `finprod`.
- `placeSection_mul_liftedLevelAway hF hFS`: if \(F(g y) = F(g)\) for all \(g \in E\) and all
  \(y\) in `D.liftedLevelAway T` (the image under `D.coverMap` of the families lying in the lifted
  levels and equal to \(1\) at the indices of \(T\)), and \(F\), \(S\) are centrally compatible at
  \(i\), then for every \(x_0\) the place section `D.placeSection i F x₀ S` is right invariant
  under `D.liftedLevelAway (insert i T)`.

## Proofs

`mulSupport_finite_of_eq_one`. A family \(x\) of the restricted product has \(x_j\) in the lifted
level for all but finitely many \(j\). Outside \(S_0\) and this finite exceptional set,
\(\Phi_j(x_j) = 1\), so the support lies in a finite union.

`coverMap_mem_localCommutant_of_eq_one`. The image of \(k \in E_i\) under \(j_i\) is
`D.coverMap` of the family `mulSingle i k`, equal to \(k\) at \(i\) and to \(1\) elsewhere. Since
`D.coverMap` is a homomorphism it suffices that `mulSingle i k` commutes with \(x\) in the
restricted product, which is checked index by index: at \(i\) because \(x_i = 1\), elsewhere
because `mulSingle i k` is \(1\) there.

`placeSection_coverMap_eq_finprod`. By `coverMap_eq_mul_localEmbedding` (module
`KPPlaceSplitSections`), \(\mathrm{coverMap}(x) = \mathrm{coverMap}(x \cdot
\mathrm{mulSingle}(i, x_i)^{-1}) \cdot j_i(x_i)\), whose first factor is in
`D.localCommutant i` (`coverMap_mul_inv_mulSingle_mem_localCommutant`). Hence by
`placeSection_mul_localEmbedding_eq` the left side equals \(F(\mathrm{coverMap}(x'))\, S(x_i)\),
where \(x' = x \cdot \mathrm{mulSingle}(i, x_i)^{-1} \cdot \mathrm{mulSingle}(i, b_i)\) agrees with
\(x\) away from \(i\) and has \(x'_i = b_i\). By `hF` this is
\(\prod^f_j \Phi_j(x'_j) \cdot S(x_i)\). Both finite products are split off at \(i\) with
`mul_finprod_cond_ne`, the finiteness of the supports coming from `mulSupport_finite_of_eq_one`
(for \(\Phi'\), the support is contained in that of \(\Phi\) together with \(i\)). The remaining
products over \(j \ne i\) agree term by term, and the factors at \(i\) are \(\Phi_i(b_i)\) and
\(S(x_i) = \Phi'_i(x_i)\).

`placeSection_mul_liftedLevelAway`. Write \(y = \mathrm{coverMap}(x)\) with \(x\) in the lifted
levels and \(x_j = 1\) for \(j \in T \cup \{i\}\). Then \(y \in\) `D.localCommutant i` by
`coverMap_mem_localCommutant_of_eq_one`, and \(y \in\) `D.liftedLevelAway T`. Split
\(g = c \cdot j_i(k)\) with the chosen splitting `splitCommutant`, `splitLocal`
(\(c \in\) `D.localCommutant i`). Since \(y\) commutes with \(j_i(k)\),
\(g y = (c y) \cdot j_i(k)\) with \(c y \in\) `D.localCommutant i`. By
`placeSection_mul_localEmbedding_eq` applied to both splittings, the two values are
\(F(c y\, j_i(x_0))\, S(k)\) and \(F(c\, j_i(x_0))\, S(k)\); since \(y\) commutes with
\(j_i(x_0)\), \(c y\, j_i(x_0) = c\, j_i(x_0)\, y\), and the right invariance of \(F\) under
`D.liftedLevelAway T` makes them equal.
