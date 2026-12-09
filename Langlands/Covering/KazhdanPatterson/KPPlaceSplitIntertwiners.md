# Intertwining maps from a local principal series built at one place

Let \(D\) be restricted-product cocycle data with adelic cover \(\tilde G\),
\(j_i\) the inclusion of the local cover \(\tilde G_i\) at the index \(i\), and
\(\Phi:\tilde G_i\to\tilde G_F\) an isomorphism onto the cover \(\tilde G_F\) of
\(\mathrm{GL}_r(F)\), \(F\) a nonarchimedean local field, of a genuine principal
series \(V(P)\) (`KPPrincipalSeriesCharacter`). For \(f\in V(P)\) write
\(S_f(y)\) for its scalar value at \(y\) (`scalarValue`). The module
`KPPlaceSplitIntertwiners` builds linear maps
\(V(P)\to\{\tilde G\to\mathbb C\}\) intertwining \(V(P)\) with right
translation through \(j_i\circ\Phi^{-1}\), from the functions
`placeSection` of `KPPlaceSplitSections`, and expands functions on
\(\tilde G\) through them.

## Scalar values in every rank

`kpBorelRadical D hn` is the lifted unipotent radical \(N\) of the covered Borel
subgroup and `kpBorelHalfModulus D hn` the half modulus \(\delta^{1/2}\) of the
covered torus, both from `kpParabolicTriple` of the singleton block shape, for
every \(r\) (the existing forms `kpWhittakerSubgroup` and `kpTorusHalfModulus`
require \(r=m+1\)).

- `scalarValue_mul_of_rank`: \(S_f(ay)=\delta^{1/2}(a)\,\chi_P(a)\,S_f(y)\) for
  \(a\) in the inducing subgroup (`inducedScalar_mul`).
- `scalarValue_radical_mul`: \(S_f(uy)=S_f(y)\) for \(u\in N\)
  (`inducedScalar_unipotent_mul`).
- `exists_scalarValue_eq_of_rank`: a function on \(\tilde G_F\) that is left
  invariant under \(N\), transforms like a scalar value under the inducing
  subgroup and is right invariant under an open subgroup is \(S_f\) for some
  \(f\) (`exists_inducedScalar_eq`).

## Expansion at one place (any index set)

- `localSlice`: \(k\mapsto F_0(y\,j_i(\Phi^{-1}k))\).
- `exists_finset_eq_sum_placeSection`: let \(F_0\) be left invariant under
  \(j_i\Phi^{-1}(N)\), satisfy
  \(F_0(j_i\Phi^{-1}(a)\,e)=\delta^{1/2}(a)\chi_P(a)F_0(e)\) for \(a\) in the
  inducing subgroup, and be right invariant under \(j_i\Phi^{-1}(K')\) for an
  open subgroup \(K'\). Then there are finitely many \(x\in\tilde G_F\) and
  vectors \(f_x\in V(P)\) with
  \[
  F_0=\sum_x \mathrm{placeSection}\,i\,F_0\,(\Phi^{-1}x)\,(S_{f_x}\circ\Phi).
  \]
  *Proof.* Take \(X\) and \(f_x\) from the finite interpolation of
  \(K'\)-fixed vectors (`exists_scalarValue_interpolation`). For \(g\) with
  chosen splitting \(g=y\,j_i(k)\), \(y\) commutes with the image of \(j_i\), so
  the local slice at \(y\) satisfies the hypotheses of
  `exists_scalarValue_eq_of_rank`; it is the scalar value function of a vector
  fixed by \(K'\) (`scalarValue_injective`, `scalarValue_action`), and
  interpolating that vector and evaluating at \(\Phi(k)\) gives
  \(F_0(g)=\sum_x F_0(y\,j_i(\Phi^{-1}x))\,S_{f_x}(\Phi k)\), which is the
  right-hand side at \(g\).
- `isCentrallyCompatible_scalarValue`: suppose \(F_0\) has the same left
  covariance under the inducing subgroup as the scalar values (the hypothesis
  `hΩ`: \(F_0(j_i(\Phi^{-1}a)\,e)=\delta^{1/2}(a)\chi_P(a)\,F_0(e)\) for \(a\)
  in the inducing subgroup), and \(\Phi\) carries the centre of \(\tilde G_i\)
  into the inducing subgroup. Then \(F_0\) and \(S_f\circ\Phi\) are centrally
  compatible: for central \(z\) and \(a=\Phi(z)\), both sides pick up
  \(\delta^{1/2}(a)\chi_P(a)\), on the side of \(F_0\) by `hΩ`, using that
  \(j_i(z)\) commutes with every element, and on the side of \(S_f\) by the
  transformation law of the scalar values. The centre condition alone does not
  suffice: in the split degree-one cover of \(\mathrm{GL}_1(\mathbb Q_p)\), with
  \(\Phi\) the identity, trivial inducing character and \(S_f=1\), the indicator
  \(F_0\) of \(\mathbb Z_p^\times\) fails compatibility at \(z=p\).
- `placeIntertwiner`: \(f\mapsto\mathrm{placeSection}\,i\,F_0\,(\Phi^{-1}x_0)\,
  (S_f\circ\Phi)\), linear by `placeSection_add`, `placeSection_smul`.
- `placeIntertwiner_representation`: if \(F_0\) and \(S_f\circ\Phi\) are
  centrally compatible for every \(f\in V(P)\) (the hypothesis `hFS`, supplied
  in applications by `isCentrallyCompatible_scalarValue`), the map intertwines
  the principal series with right translation through \(j_i\circ\Phi^{-1}\).
  *Proof.* `placeSection_mul_localEmbedding`, which needs that compatibility for
  \(f\), turns right translation by \(j_i(\Phi^{-1}h)\) into right translation
  of \(S_f\circ\Phi\) by \(\Phi^{-1}h\), and `scalarValue_action` identifies the
  result with \(S_{hf}\circ\Phi\).

## Number fields

For the Kazhdan–Patterson levels of a number field \(K\)
(`adelicTameLinearLevel`), with \(p\) the projection to
\(\mathrm{GL}_r(\mathbb A_K)\) and a finite place \(v\). Here \(j_v\) is
\(j_i\) for the index \(i\) of \(v\), the inclusion of the local cover of the
adelic cocycle data at \(v\), and \(\Phi\) is an isomorphism from that local
cover onto the cover of the principal series; \(j_v\circ\Phi^{-1}\) is
therefore defined on the latter cover.

- `kpAdelicGLEval_kpNumberFieldAdelicProjection`: the local matrix of the image
  at a place is the coordinate there; `kpAdelicGLEval_inl_ofInfinite`: an
  archimedean adelic matrix is trivial at every finite place;
  `mem_localCommutant_of_eq_ofInfinite`: hence elements over archimedean
  matrices commute with the image of \(j_v\).
- `placeIntertwiner_mem_borelInducedFunctions`: let \(H\) be a family of local
  subgroups with restricted product \(\tilde H_*\) (`kpAdelicLocalProduct`),
  \(\omega'\) a character of \(\tilde H_*\). Suppose that \(H_v\) contains the
  centre of the local cover of \(D\) at \(v\) (the hypothesis `hcent`, a
  condition on \(H\) alone). Suppose that \(\Phi\) is continuous, carries
  \(H_v\) onto the inducing subgroup of \(P\) (`hH`, `hHP`), and carries the
  lifted local unipotent group (`kpLocalLiftedUnipotent`) of the local factor
  of \(D\) at \(v\) into the unipotent radical \(N\) of the covered Borel
  subgroup for \(P\) (`hU₂`). Finally suppose
  \(\delta^{1/2}(a)\chi_P(a)=\omega'(j_v\Phi^{-1}a)\,\delta_B^{1/2}(j_v\Phi^{-1}a)\)
  for \(a\) in the inducing subgroup (`hchar`).
  Then for \(F_0\) in `borelInducedFunctions p U H̃_* ω'` every
  `placeIntertwiner` value lies in that space. *Proof.* The centre lies in
  \(H_v\), which \(\Phi\) carries onto the inducing subgroup, and the law of
  \(F_0\) under \(j_v(H_v)\subseteq\tilde H_*\) together with the character
  identity gives the covariance of \(F_0\) under \(j_v\circ\Phi^{-1}\) of the
  inducing subgroup; so `isCentrallyCompatible_scalarValue` makes \(F_0\) and
  \(S_f\circ\Phi\) centrally compatible, which every result of
  `KPPlaceSplitSections` used here requires. Continuity, finite level and
  archimedean smoothness then come from `continuous_placeSection`,
  `placeSection_eventually_mul_eq` and `isArchimedeanSmooth_placeSection`: the
  vector \(f\) is fixed by an open subgroup, so one neighbourhood of \(1\)
  leaves \(S_f\circ\Phi\) right invariant at every point; this uniform
  invariance is what finite level needs, and it implies the pointwise local
  constancy that continuity needs. For the law under
  \(\tilde H_*\), write \(m\in\tilde H_*\) as the image of a family \(b\) and
  split it as the image of \(b\) without its \(v\)-coordinate, which lies in
  \(\tilde H_*\) and commutes with \(j_v\), times \(j_v(b_v)\); then
  `placeSection_mul_eq` and the two transformation laws give the factor
  \(\omega'(m)\delta_B^{1/2}(m)\). For a lifted unipotent element
  \(q=U(X)\), let \(q_v\) be the canonical lift of the \(v\)-component of
  \(X\) (`kpLocalUpperUnipotentLift`); \(q\,j_v(q_v)^{-1}\) is trivial at \(v\),
  hence in the commutant, \(F_0\) is invariant under \(q\) and under
  \(j_v(q_v^{-1})\) (`apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent`),
  and \(S_f\) under \(\Phi(q_v)\in N\).
- `exists_sum_rightTranslationIntertwiners`: if moreover \(\Phi^{-1}\) is
  continuous and carries \(N\) into the lifted local unipotent group, every
  \(F_0\) in that space is a finite sum \(\sum_x T_x(f_x)\) of values of linear
  maps \(T_x\) into the space intertwining \(V(P)\) with right translation
  through \(j_v\circ\Phi^{-1}\); `mem_iSup_range_rightTranslationIntertwiners`
  is the same as membership in the span of their ranges. *Proof.* The open
  subgroup \(K'\) comes from the finite level of \(F_0\), pulled back by the
  continuous map \(j_v\circ\Phi^{-1}\) and shrunk to an open subgroup (the local
  cover is nonarchimedean); the elements \(j_v(k)\) have trivial archimedean
  component. Then apply `exists_finset_eq_sum_placeSection` and the two
  previous items.

## The inducing data attached to \(H\) and \(\omega'\)

- `center_le_of_isKPLocalMaximalAbelianFamily`: a central element of a local
  cover lies in every maximal commutative subgroup of the torus preimage (its
  image is central in \(\mathrm{GL}_r\), hence scalar,
  `Matrix.GeneralLinearGroup.center_eq_range_scalar`).
- `starLocalSubgroup`, `starLocalCharacter`: the subgroup of the covered torus of
  \(\tilde G_F\) carried by \(\Phi^{-1}\) into \(H_v\), and the character
  \(a\mapsto\omega'(j_v\Phi^{-1}a)\).
- `isMaximalCommutative_starLocalSubgroup`: if \(\Phi\) identifies the torus
  preimages and \(H\) is as in `IsKPLocalMaximalAbelianFamily`, the subgroup is
  maximal commutative (an element of the torus commuting with it is carried by
  \(\Phi^{-1}\) to an element commuting with \(H_v\), which lies in \(H_v\) by
  `mem_of_commute_of_isKPLocalMaximalAbelianFamily`).
- `starPrincipalSeriesCharacter`: the resulting inducing data, given a
  continuous \(\omega'\) whose values on the coefficients are those of the
  faithful coefficient character.

## Sources and provenance

The construction is derived. Kazhdan and Patterson (*Metaplectic forms*, Publ.
Math. IHÉS 59, 1984, §II.1, pp. 107–109 and p. 114) identify \(\mathcal F_0(\omega)\)
with functions induced from \(\omega_*\) on \(\tilde H_{*,\mathbb A}\) and write
the normalized long intertwining operator on pure tensors of local vectors; the
maps of this module realize, for one place, the factorization of induced
functions into a local vector at \(v\) and a function of the other coordinates
that this uses.
