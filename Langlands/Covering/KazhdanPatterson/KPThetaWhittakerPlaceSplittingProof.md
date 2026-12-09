# Proof of the splitting of the Jacquet integral at an added place

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingProof` proves
`Langlands.KazhdanPatterson.KPThetaWhittakerPlaceSplittingStatement` of the module
`KPThetaWhittakerPlaceSplittingStatement`: on the number field cover of
\(\mathrm{GL}_r(\mathbb A_K)\) built from the Hilbert symbol, with an injective central character
\(\varepsilon\) and a covolume-one Haar measure \(\mu\) on \(\mathbb A_K\), there is a finite set
\(S_0\) of places such that for every finite \(S \supseteq S_0\), every place \(v \notin S\) and the
data of `KPThetaWhittakerPlaceSplittingProperties`,
\[
\Lambda_{S \cup \{v\}}(\eta\,\iota_v(u), f) = \Lambda_S(\eta, f)\, J_v(u).
\]
This is the factorization of the Jacquet integral of a pure tensor at one place used by Kazhdan and
Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 119. The intermediate results
of the module are internal steps of the proof; none is a literature statement formalized verbatim.

## Notation

The notation is that of `KPThetaWhittakerPlaceSplittingStatement.md`. In addition:
`KTheory.NumberFieldPlace K` is the set of places, `kpNumberFieldIntegralRings v` the ring
\(\mathcal O_v\), `kpAdeleEval v` the component at \(v\) and `kpAdeleSingle v` the embedding of
\(K_v\) into the adeles at \(v\). `D` is restricted product cocycle data over the tame linear levels
`adelicTameLinearLevel` with a commutative coefficient group \(A\) and `hA : ∀ a, a ^ n = 1`;
`D.liftedLevel v` is the lifted level \(\widetilde K_v\), `D.coverMap` the map from families of
local cover elements to the adelic cover and `D.localEmbedding v` the embedding \(\iota_v\).
The coordinates \(Y\) of the unipotent radical are indexed by the inversions `W` of the longest
permutation \(w_0\) (`Fin.revPerm`); `kpWeylUnipotentFamily D hA Y` is the family \(x_Y\) of the
canonical local lifts of the unipotent matrix with coordinates \(Y\), `weylInversionMatrix` the
matrix with these coordinates and `simpleRootEntrySum` the sum \(\sum_i Y_{i,i+1}\) of its entries
just above the diagonal. `GroupScheme.GeneralLinear.permGL F Fin.revPerm` is the permutation matrix
of \(w_0\) and `sectionMap` the set-theoretic section \(s_v\) of a local cover.

## Results

Coordinates:

- `weylInversionMatrix_apply_map`, `simpleRootEntrySum_weylInversionMatrix_map`: the matrix with
  coordinates \(g \circ Y\) and the sum of its entries above the diagonal are the images under an
  additive map \(g\) of those with coordinates \(Y\).
- `simpleRootEntrySum_weylInversionMatrix_mem`: if all coordinates lie in a subring, so does the
  sum of the entries above the diagonal.

On a cover `D` as above:

- `kpWeylUnipotentFamily_apply`: the component of \(x_Y\) at \(v\) is the local lift
  `kpLocalUpperUnipotentLift D hA v` of the unipotent matrix with coordinates \(Y_v\).
- `kpAdeleEval_add_kpAdeleSingle_of_ne`, `kpWeylUnipotentFamily_add_kpAdeleSingle_apply_of_ne`:
  adding adeles supported at \(v\) to the coordinates changes neither the components at another
  place \(w\) nor the component of \(x_Y\) at \(w\).
- `kpWeylUnipotentFamily_apply_mem_liftedLevel`: at a tame place where all \(Y_v\) are integral,
  the component of \(x_Y\) lies in the lifted level.
- `psi_simpleRootEntrySum_eq_mul`: for a character \(\psi\) of \(\mathbb A_K\),
  \(\psi(-\textstyle\sum Y_{i,i+1}) = \psi(-\sum Z_{i,i+1})\,\psi_v(-\sum (Y_v)_{i,i+1})\) with
  \(Z = Y - Y_v\) and \(\psi_v = \psi \circ\) `kpAdeleSingle v`.
- `permGL_mem_adelicTameLinearLevel`: at a tame place the permutation matrix of \(w_0\) lies in
  \(\mathrm{GL}_r(\mathcal O_v)\).
- `eq_inv_sectionMap_permGL_of_mem_liftedLevel`: at a tame place, an element of the lifted level
  whose image in \(\mathrm{GL}_r(K_v)\) is \(w_0^{-1}\) equals \(s_v(w_0)^{-1}\).
- `kpPlaceSetWhittakerIntegral_insert_eq_mul`: the splitting on a general cover `D`. Assume
  - the local covers are topological groups, the lifted levels are open at almost every place and
    each local projection is a local homeomorphism (`hOpen`, `hπ`); \(\sigma\) lifts the rational
    embedding of \(\mathrm{GL}_r(K)\) (`hσ`), and \(\mu\) is an additive Haar measure on the adeles
    for the Borel \(\sigma\)-algebra;
  - \(p\) is a tame finite place, \(\mu_p\) satisfies `IsKPPlaceHaar`, and
    \(\psi(\texttt{kpAdeleSingle } p\ c) = 1\) for every \(c \in \mathcal O_p\);
  - \(S\) is a finite set of places with every place outside \(S\) tame, \(p \notin S\), and
    \(S' = S \cup \{p\}\) (stated as membership: \(w \in S' \iff w = p \lor w \in S\));
  - \(f(\mathrm{coverMap}(y)) = \prod^{\mathrm f}_w \Phi_w(y_w)\) for every family \(y\), with
    \(\Phi_w = 1\) on the lifted level for every \(w \notin S\);
  - \(x_b\) is a family with \(\mathrm{coverMap}(x_b) = \sigma(w_0)^{-1}\), whose component at
    \(p\) lies in the lifted level and equals \(s_p(w_0)^{-1}\);
  - \(x\) is a family with \(x_w\) in the lifted level for every \(w \notin S\) and
    \(\Phi_p(x_p g) = \Phi_p(g)\) for every \(g\).

  Then for every \(u\) in the local cover at \(p\),
  \[
  \Lambda_{S'}(\mathrm{coverMap}(x)\,\iota_p(u), f) = \Lambda_S(\mathrm{coverMap}(x), f)\cdot
  J_p(u),
  \]
  where \(J_p\) is `kpLocalJacquetIntegral D hA p μp ψ_p Φ_p` with
  \(\psi_p = \psi \circ\) `kpAdeleSingle p`.

On the number field cover:

- `kpThetaWhittakerPlaceSplittingProperties_numberField`: the property
  `KPThetaWhittakerPlaceSplittingProperties` of the cover
  `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` with the rational lift
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, for an injective \(\varepsilon\) and a
  measure \(\mu\) with `IsCovolumeOneAdeleHaar μ`.
- `kpThetaWhittakerPlaceSplittingStatement : KPThetaWhittakerPlaceSplittingStatement`, obtained by
  applying the previous theorem to the data of the statement.

## Proof

**The general splitting** (`kpPlaceSetWhittakerIntegral_insert_eq_mul`). Write \(G_T\) for the set
of coordinates \(Y\) with \(\mathrm{coverMap}(x_Y) \in\) `kpPlaceSetCover D T`. By
`coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff`, \(Y \in G_T\) if and only if
\(Y_w\) is integral at every \(w \notin T\); hence \(Y \in G_S\) if and only if \(Y \in G_{S'}\)
and \(Y_p \in \mathcal O_p^W\). As in `KPPlaceSetJacquetSwap`, both integrals are set integrals of
the integrand \(Y \mapsto f(y\, x_b\, x_Y)\,\overline\psi(\sum Y_{i,i+1})\) over \(G_T\)
(`kpPlaceSetWhittakerIntegral_eq_setIntegral`, `kpJacquetIntegrand_coverMap`), and both are
written as integrals over all \(Y\) of the indicator of \(G_T\) times the integrand.

The left side has \(y = x \cdot \iota_p(u)\), which is \(\mathrm{coverMap}\) of the family equal to
\(x_p u\) at \(p\) and to \(x_w\) elsewhere. Separating the factor at \(p\) of the finite product
(`mul_finprod_cond_ne`) and of the character (`psi_simpleRootEntrySum_eq_mul`), and using
\(\Phi_p(x_p g) = \Phi_p(g)\) and \(x_{b,p} = s_p(w_0)^{-1}\), the integrand times the indicator of
\(G_{S'}\) is \(g(Y)\, h(Y_p)\), where
\[
g(Y) = 1_{G_{S'}}(Y) \prod_{w \neq p} \Phi_w\bigl((x\, x_b\, x_Y)_w\bigr)\,
  \overline\psi\Bigl(\sum (Y - Y_p)_{i,i+1}\Bigr),
\quad
h(c) = \Phi_p\bigl(u\, s_p(w_0)^{-1}\, \tilde n_p(c)\bigr)\,\overline{\psi_p}\Bigl(\sum c_{i,i+1}\Bigr),
\]
and \(h\) is the integrand of the local Jacquet integral \(J_p(u)\). For the right side, on
\(G_S\) the components at \(p\) of \(x\), \(x_b\) and \(x_Y\) lie in the lifted level
(`kpWeylUnipotentFamily_apply_mem_liftedLevel`), so the factor \(\Phi_p\) is \(1\), and
\(\psi_p\) of the integral element \(-\sum (Y_p)_{i,i+1}\)
(`simpleRootEntrySum_weylInversionMatrix_mem`) is \(1\). So the integrand times the indicator of
\(G_S\) is \(g(Y)\, 1_{\mathcal O_p^W}(Y_p)\). The function \(g\) does not change when adeles
supported at \(p\) are added to the coordinates: membership in \(G_{S'}\) does not involve \(p\),
the components of \(x_Y\) away from \(p\) do not change
(`kpWeylUnipotentFamily_add_kpAdeleSingle_apply_of_ne`), and neither does \(Y - Y_p\). The
splitting of the Haar measure at \(p\), `integral_mul_kpAdeleEval_eq` of the module
`KPAdelePlaceHaarSplitting`, then gives the identity.

**The number field cover** (`kpThetaWhittakerPlaceSplittingProperties_numberField`). Choose a
family \(x_b\) with \(\mathrm{coverMap}(x_b) = \sigma(w_0)^{-1}\) (the map `coverMap` is
surjective). The set \(S_0\) is the union of three finite sets:

- `kpStarExceptionalPlaces D H` (finite by `kpStarExceptionalPlaces_finite`): the places that are
  not tame, which include the archimedean places, and those where the intersection of the lifted
  level with the torus preimage is not contained in \(H_v\);
- the places \(w\) where \(\psi\) is nontrivial on \(\mathcal O_w\) embedded at \(w\) (finite by
  `finite_setOf_kpAdeleSingle_ne_one`, since \(\psi\) is continuous);
- the places \(w\) where \((x_b)_w\) is not in the lifted level (finite since \(x_b\) is an element
  of the restricted product).

Let \(S \supseteq S_0\) be finite, \(v \notin S\), and \(f\) a pure tensor
\(f(\mathrm{coverMap}(y)) = \prod^{\mathrm f}_w \Phi_w(y_w)\) with \(\Phi_w = 1\) on the lifted level
outside \(S\). If \(f\) vanishes on the image of `coverMap`, which is everything, both sides are
\(0\). Otherwise, \(v\) is tame, hence a finite place \(p\). Write
\(\eta = \mathrm{coverMap}(x_\eta)\) with \((x_\eta)_w\) in the lifted level for \(w \notin S\)
(`mem_kpPlaceSetCover_iff`); each \((x_\eta)_w\) lies in the torus preimage
(`coverMap_mem_kpAdelicTorusPreimage_iff`). Since \(p \notin\) `kpStarExceptionalPlaces D H`,
\((x_\eta)_p\) lies in \(H_p\), so \(\iota_p((x_\eta)_p)\) lies in `kpAdelicLocalProduct D H`,
under which \(f\) is left equivariant (`mem_borelInducedFunctions`). The local left law of a pure
tensor (`RestrictedProductCocycleData.local_left_law`) then gives
\(\Phi_p((x_\eta)_p g) = c\, \Phi_p(g)\) for a constant \(c\); taking \(g = 1\), where both
\((x_\eta)_p\) and \(1\) lie in the lifted level, gives \(c = 1\). The component \((x_b)_p\) lies in the lifted level and has image \(w_0^{-1}\)
(`coverMap_right_apply`, `kpNumberFieldAdelicRationalLift_right`), so it is \(s_p(w_0)^{-1}\) by
`eq_inv_sectionMap_permGL_of_mem_liftedLevel`. Finally \(\Phi_p\) is the normalized spherical
vector `kpLocalSphericalVector` of the statement by
`WeilHilbertSymbol.kpNumberField_eq_kpLocalSphericalVector_of_pureTensor` of the module
`KPMaximalAbelianSphericalFactors`. Its hypotheses include the injectivity of \(\varepsilon\)
and the genuineness \(f(\zeta e) = \varepsilon(\zeta) f(e)\) for the roots of unity \(\zeta\) in
the centre, which follows from the equivariance of \(f\) under `kpAdelicLocalProduct D H`, the
conditions `IsKPStarCharacter` on \(\omega'\) and `IsKPEisensteinCharacter` on \(\omega\), and the
triviality of the Borel half modulus on central elements. The general splitting with \(x = x_\eta\) and
\(S' = S \cup \{p\}\) gives the identity.
