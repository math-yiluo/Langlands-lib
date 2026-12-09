# The cover at one finite place inside the adelic cover

Let \(\tilde G_{\mathbb A}\) be the adelic cover of a restricted product of
central extensions (`RestrictedProductCocycleData`) and
\(j_i:\tilde G_i\to\tilde G_{\mathbb A}\) the inclusion of the local cover at
the index \(i\) (`RestrictedProductCocycleData.localEmbedding`). The module
`KPExceptionalLongResiduePlacePlumbing` collects the facts about \(j_v\), at a
finite place \(v\) of a number field \(K\), that are used to compare
intertwining maps of a genuine principal series of the Kazhdan–Patterson cover
of \(\mathrm{GL}_r(K_v)\) with functions on the adelic Kazhdan–Patterson cover.
Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984) build the
adelic cover from the local covers and include each local cover in it in §0.2
(pp. 49–51); on p. 114 (§II.1) they write the normalized long intertwining
operator on a pure tensor as a scalar times the tensor product of the local
long intertwining operators, and Theorem II.2.1 (p. 118) identifies the local
factors of the residual representation. Every statement of the module is
elementary; it records the bookkeeping between the local and the adelic
coordinates used for that comparison.

## Splitting off one place

- `RestrictedProductCocycleData.localCommutant i`: the subgroup of elements
  of the adelic cover commuting with every \(j_i(x)\); `mem_localCommutant`
  unfolds membership.
- `exists_eq_localCommutant_mul_localEmbedding i e`: every \(e\) is \(y\,j_i(x)\) with \(y\) in
  `localCommutant i` and \(x\) lying over the \(i\)-th coordinate of \(e\).
  *Proof.* Write \(e\) as the image of a restricted family \(y'\)
  (`coverMap_surjective`); with \(s\) the family equal to \(y'_i\) at \(i\) and
  to \(1\) elsewhere (`RestrictedProduct.mulSingleMonoidHom`), take
  \(y\) the image of \(y's^{-1}\) and \(x=y'_i\). The family \(y's^{-1}\) is
  \(1\) at \(i\), so it commutes coordinatewise with every single-place family.
- `exists_inv_mul_localEmbedding_mul i e`: conjugation by \(e\) acts on the
  image of \(j_i\) as conjugation by a local element \(x\) over the \(i\)-th
  coordinate of \(e\): with \(e=y\,j_i(x)\) as above, \(y\) commutes with
  \(j_i(z)\), so \(e^{-1}j_i(z)e=j_i(x^{-1}zx)\).

## The image of \(j_v\) in \(\mathrm{GL}_r(\mathbb A_K)\)

For the Kazhdan–Patterson levels of a number field (`adelicTameLinearLevel`
with `kpNumberFieldIntegralRings` and `kpNumberFieldTamePlaces`):

- `infinite_kpNumberFieldAdelicProjection_localEmbedding`: the image of
  \(j_v(x)\) at a finite place \(v\) has trivial archimedean component, since
  the coordinates of \(j_v(x)\) away from \(v\) are \(1\)
  (`localEmbedding_right`).
- `kpNumberFieldAdelicProjection_localEmbedding_of_diagonal`: if \(x\) lies
  over \(\mathrm{diag}(t)\) at a place \(w\), then \(j_w(x)\) lies over the
  adelic diagonal matrix of the one-place ideles of the \(t_i\)
  (`kpPlaceIdeleInclusion`); checked place by place with
  `kpAdelicGL_ext`, using `kpAdeleEval_kpPlaceIdeleInclusion_self` and
  `kpAdeleEval_kpPlaceIdeleInclusion_of_ne`.

## The local half modulus

Over a nonarchimedean local field \(F\), let \(\rho_i=(r-1-2i)/2\)
(`PrimitiveAdelicHeight.borelRho`, indices from \(0\)).

- `sqrt_prod_Ioi_div_eq_prod_rpow_borelRho`: for positive reals \(a_i\),
  \(\sqrt{\prod_{i<j}a_i/a_j}=\prod_i a_i^{\rho_i}\). Taking logarithms, this
  is \(\tfrac12\sum_{i<j}(\log a_i-\log a_j)=\sum_i\rho_i\log a_i\)
  (`PrimitiveAdelicHeight.sum_positiveRoots`).
- `coe_upperRootProduct_one`: the root product of the identity permutation
  (`GeneralLinear.upperRootProduct F 1 t`) is \(\prod_{i<j}|t_i|/|t_j|\).
- `kpParabolicTriple_inverseHalfModulus_of_diagonal` (for \(r\ne0\)): at an
  element of the covered torus over \(\mathrm{diag}(t)\), the
  `inverseHalfModulus` of the Borel parabolic triple
  `kpParabolicTriple σ D hn (BlockShape.singletons r)` is
  \(\bigl(\prod_i|t_i|^{\rho_i}\bigr)^{-1}\). *Proof.* The modulus of the
  triple is `kpTorusModulus`, which `kpTorusModulus_eq` evaluates as the root
  product of the identity; the two previous lemmas take its square root.

## Unipotent invariance

- `apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent`: let \(f\) be a
  function on the adelic cover that is left invariant under the lifts \(L\) of
  the adelic block unipotent radicals (`IsUnipotentLift`). Then
  \(f(j_v(y)e)=f(e)\) for every \(y\) in the canonical lift of the local upper
  unipotent group (`kpLocalLiftedUnipotent`). *Proof.* The \(y\) with this
  property form a submonoid; `kpLocalLiftedUnipotent_le_of_blockUnipotent`
  reduces to the lifted block unipotent elements, and
  `localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent` identifies their
  images under \(j_v\) with values of \(L\).

## Weyl twists

For a central extension \(\tilde G\) of \(\mathrm{GL}_r(F)\), a character
\(Q\) of the centre of the covered torus and a lift \(g\) of the permutation
matrix of \(w\), the twist `kpWeylTwist σ hg Q` is \(z\mapsto Q(g^{-1}zg)\).

- `exists_kpWeylTwist_apply_eq`: \({}^{w}Q(z)=Q(z')\) for a central element
  \(z'\) with underlying element \(g^{-1}zg\).
- `conjugateCharacter_eq_kpWeylTwist`: let \(j:\tilde G\to E\), \(M\le E\),
  \(\omega_1\) the conjugate of a character \(\omega\) of \(M\) by \(x\in E\)
  (`IsConjugateCharacter`), and \(Q\) agree with \(\omega\) through \(j\). If
  \(x^{-1}j(y)x=j(g'^{-1}yg')\) for a lift \(g'\) of the permutation matrix of
  \(w\), then \(\omega_1(j(z))={}^{w}Q(z)\) whenever \(j(z)\in M\): the twist
  does not depend on the lift (`kpWeylTwist_eq`), and
  \(\omega_1(j(z))=\omega(x^{-1}j(z)x)=\omega(j(g'^{-1}zg'))\).
- `exists_kpWeylTwist_apply_eq_of_diagonal`: if \(z\) lies over
  \(\mathrm{diag}(t)\), then \({}^{w}Q(z)=Q(z')\) with \(z'\) over
  \(\mathrm{diag}(t\circ w)\) (`GeneralLinear.permutation_inv_conj_diagonal`).
- `exists_center_leviPreimage_of_diagonal_pow`: for coefficients in the
  \(n\)-th roots of unity, every \(\mathrm{diag}(b)^n\) lifts to the centre of
  the covered torus (`pow_mem_center_leviPreimage_singletons`).
- `kpWeylTwist_ne_of_norm_eq`: if \(z\) lies over \(\mathrm{diag}(t)\) and,
  for every permutation \(u\), \(|Q|\) equals \(f(u)\) at every central element
  over \(\mathrm{diag}(t\circ u)\), then \({}^{w}Q(z)\ne{}^{w'}Q(z)\) when
  \(f(w)\ne f(w')\), by the previous lemma.

## At a finite place of a number field

Here \(\tilde G_{\mathbb A}\) is the cover of the adelic cocycle data
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, \(\tilde G_v\) the local
Kazhdan–Patterson cover `WeilHilbertSymbol.kpFinitePlaceLocalCocycle` of
\(\mathrm{GL}_r(K_v)\), identified with the local factor of the adelic data by
`WeilHilbertSymbol.kpFinitePlaceCoverEquiv`, and
\(j_v=\) `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`.

- `kpFinitePlaceAdelicEmbedding_apply`: \(j_v\) is the local embedding after
  the inverse of the cover equivalence; `kpFinitePlaceCoverEquiv_symm_right`:
  this inverse preserves the underlying matrix.
- `kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent`: the inverse cover
  equivalence carries the lifted unipotent radical of the covered Borel
  subgroup (`kpRadicalSection`) into `kpLocalLiftedUnipotent`. Both maps are
  homomorphic sections over the upper unipotent group, and such a section is
  unique (`blockUnipotentSplitting`, whose hypotheses hold because the
  coefficients are \(n\)-th roots of unity and \(n\ne0\) in \(K_v\)).
- `kpAdelicGLEval_rational_permGL` and `exists_kpFinitePlaceAdelicEmbedding_conj`:
  for the lift \(\sigma(w)\) to the adelic cover of a rational permutation
  matrix, conjugation by \(\sigma(w)\) acts on the image of \(j_v\) as
  conjugation by a lift in \(\tilde G_v\) of the permutation matrix of \(w\)
  (`exists_inv_mul_localEmbedding_mul`, with the \(v\)-component of the
  rational permutation matrix).
- `kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding`: if \(Q\)
  agrees with a character \(\omega\) of the power-centre preimage \(M\)
  (`kpPowerCenterPreimage`) through \(j_v\), and \(\omega_1\) is the conjugate
  of \(\omega\) by \(\sigma(w)\), then \(\omega_1(j_v(z))={}^{w}Q(z)\);
  `conjugateCharacter_eq_kpWeylTwist` with the previous lemma.
- `coe_full_kpPlaceIdeleInclusion_inl`: the idele norm of the one-place idele
  of \(a\in K_v^\times\) is the normalized absolute value \(|a|_v\)
  (`kpAbsoluteValueCharacter_finiteCompletion`,
  `HeckeCharacter.normPower_finiteComponent`).
- `borelHalfModulus_kpFinitePlaceAdelicEmbedding_of_diagonal`: at
  \(j_v(x)\) with \(x\) over \(\mathrm{diag}(t)\), the half modulus of the
  adelic Borel subgroup (`borelHalfModulus`) is \(\prod_i|t_i|_v^{\rho_i}\)
  (`borelHalfModulus_of_map_eq_diagonal` and the two previous facts). With
  `kpParabolicTriple_inverseHalfModulus_of_diagonal`, the local inverse half
  modulus and the global half modulus cancel on such elements.
- `exists_coe_full_kpPlaceIdeleInclusion_inl_ne_one`: the uniformizer
  (`kpFiniteUniformizer`) has idele norm \(N(v)^{-1}\ne1\).
- `exists_mem_kpPowerCenterPreimage_norm_of_diagonal_pow`: for \(x\) over
  \(\mathrm{diag}(t^n)\), \(j_v(x)\) lies in \(M\) (its image is a diagonal
  matrix of \(n\)-th powers, `diagonalMatrixUnits_pow_mem_kpPowerCenterImage`)
  and, for a character \(\omega\) of \(M\) with real exponent \(l\)
  (`IsKPEisensteinExponent`), \(|\omega(j_v(x))|=\prod_i(|t_i|^n)^{l_i}\).
- `exists_kpWeylTwist_ne_of_isKPAdelicExceptionalCharacter`: let \(\omega\) be
  exceptional (`IsKPAdelicExceptionalCharacter`) with real exponent \(l\), and
  \(Q\) agree with \(\omega\) through \(j_v\). For permutations \(w\ne w'\)
  with lifts \(g,g'\), some central element \(z\) of the covered torus, over a
  diagonal matrix and with \(j_v(z)\in M\), has
  \({}^{w}Q(z)\ne{}^{w'}Q(z)\). *Proof.* The exponent satisfies
  \(n(l_i-l_j)=j-i\) (`IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq`), so
  \(l\) is injective. Choose \(k\) with \(w^{-1}k\ne w'^{-1}k\), a unit \(a\)
  with \(|a|_v\ne1\), and \(z\) central over
  \(\mathrm{diag}(\mathrm{mulSingle}_k(a))^n\). For any \(u\), a central
  element over the \(u\)-permuted diagonal matrix has \(|Q|=(|a|^n)^{l_{u^{-1}k}}\)
  by the previous lemma, so `kpWeylTwist_ne_of_norm_eq` applies with
  \(f(u)=(|a|^n)^{l_{u^{-1}k}}\); \(f(w)\ne f(w')\) because \(|a|^n\ne1\) and
  \(l\) is injective.
