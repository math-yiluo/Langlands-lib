# Proof: Weyl actions of the neutral fixed group

`Langlands.Endoscopy.Weighted.diagramPinnedNormalizer` proves exactly
`DiagramPinnedNormalizerStatement.{u}` from the unchanged module
[`Langlands.Endoscopy.Weighted.DiagramPinnedNormalizer`](DiagramPinnedNormalizer.md).
Let \(K\) be an algebraically closed field of characteristic zero. Let \(G\) be a group with
split pinning `p`, maximal torus \(T\) (`p.inclusion : p.torus ⟶ G`) and based root datum.
Let \(\theta\) (`θ : p.Iso p`) be an automorphism of the pinning with \(\theta^m=1\) for
some \(m>0\). Let `i : J ⟶ G` represent the neutral component of the fixed subgroup of
\(\theta\) (`IsConnectedFixed`). Then for every automorphism \(w\) of \(T\) the following are
equivalent:

- some \(x\in G(K)\) acts on \(T\) by \(w\) (`IsNormalizingPoint p.inclusion x w`), and
  \(w\theta_T=\theta_Tw\);
- some \(y\in J(K)\) has \(i(y)\) acting on \(T\) by \(w\).

The source is Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §5.2, p. 149, as explained in the statement's Markdown. The Lean proof follows the
argument sketched there: it uses the sum \(\lambda\) of the positive coroots and the sum
\(e\) of the pinned simple root vectors. The helper results are in the namespace
`Langlands.Endoscopy.Weighted.DiagramPinnedNormalizerProof`.

## General helpers

- `groupHom_injective`: `CommGroupScheme.groupHom` is injective, since it only forgets
  additive notation.
- `smul_parabolic`: conjugating the dynamic parabolic subgroup \(P(\chi)\) by a point
  \(g\) gives \(P(\operatorname{int}(g)\circ\chi)\). The proof uses `innerIso_inv_hom` and
  `FixedLeviCentralizerProof.parabolic_comp_hom`.
- `smul_torusCentralizer`: suppose a point \(g\) normalizes a torus homomorphism
  `h : T ⟶ G`, meaning `h ≫ int g = σ ≫ h` for an automorphism \(\sigma\) of the torus.
  Then \(g\) fixes `torusCentralizer h` under conjugation. Conjugation first replaces
  the centralizer of `h` by that of `h ≫ int g` (`torusCentralizer_comp_comap_of_mono`).
  The centralizers of `h` and of `σ ≫ h` are then equal, because each homomorphism factors
  through the other (`torusCentralizer_le_of_factor`).

## Tori and regular cocharacters over a field

- `range_le_parabolic`: a torus lies in the dynamic parabolic subgroup of each of its
  cocharacters. It lies in its own centralizer, hence in the dynamic centralizer, which
  lies in the parabolic.
- `regular_comp`: let a point \(n\) act on a torus \(T\) of `G` by \(\sigma\). If a
  cocharacter \(\nu\) of \(T\) is regular, so is \(\sigma\nu\). This holds because
  \(\sigma\) permutes the roots (`weightSpace_eq_bot_iff_of_isNormalizingPoint`).
- `regular_of_factor`: let \(S\) and \(T\) be split tori in a closed subgroup \(J\) and in
  \(G\), with `f : S ⟶ T` compatible with the inclusions. If \(\nu_S\) is a cocharacter of
  \(S\) with \(f\nu_S\) regular for \(T\), then \(\nu_S\) is regular for \(S\). Every root
  \(\beta\) of \(S\) in \(J\) is a weight of \(S\) on the Lie algebra of \(G\)
  (`roots_subset_comp`). That weight space is the sum of the \(T\)-weight spaces over the
  fiber of \(\beta\) (`weightSpace_comp_eq_iSup_fiber`). So \(\beta = \chi\circ f\) for
  some root \(\chi\) of \(T\), and \(\langle\beta,\nu_S\rangle =
  \langle\chi,f\nu_S\rangle\ne0\).
- `exists_factor`: let \(J\) be connected reductive with maximal torus `s : S ⟶ J`, and let
  `f : S ⟶ T` be compatible with the inclusions `i` and `j`. Then every cocharacter of
  \(J\) whose image in \(G\) lands in \(T\) factors through \(S\), compatibly with `f`.
  The image of such a cocharacter centralizes \(S\), and \(Z_J(S)=S\)
  (`maximalTorusCentralizer`). The factorization comes from
  `SubgroupFunctor.IsRepresentedBy.liftOfLE`.
- `exists_torus` (for \(K\) algebraically closed): let \(\nu\) be a regular cocharacter of
  the maximal torus \(T\) of a connected reductive \(G\), and let \(\nu_J\) be a lift of
  \(\nu\) to a closed subgroup \(J\). Then \(\nu_J\) factors through a split maximal torus
  \(S\) of \(J\) lying in \(T\), with \(Z_G(S)=T\). The torus \(S\) comes from
  `cocharacterMaximalSplitTorus`; it is maximal since tori over \(K\) are split. Since
  \(S\) commutes with \(\nu\), its centralizer lies in \(Z_G(\nu)=T\), using
  `genericCentralizer` and `maximalTorusCentralizer`. It contains \(T\), because \(S\)
  factors through \(T\).
- `exists_lie_lift`: a tangent vector of \(G\) fixed by \(\theta\) lies in the Lie algebra
  of \(J\). It lies in the fixed subgroup scheme. The open immersion of \(J\) into that
  scheme lifts tangent vectors
  (`FixedTorusCentralizer.exists_lieKernel_lift_of_isOpenImmersion`).

## The pinned cocharacter and the pinning vector

Write \(\Delta\) for the simple roots (`p.base.support`) and \(e=\sum_{a\in\Delta}X_a\)
for the sum of the pinned root vectors.

- `exists_regular_fixed_dominant`: the positive coroot sum \(\lambda\)
  (`BasedBorelExponent.positiveCorootSum`) is regular and fixed by \(\theta_T\), and it
  pairs nonnegatively with every simple root. A root \(\alpha\) pairs with it to twice
  the height of \(\alpha\) (`pairing_root_positiveCorootSum`). That pairing is never zero,
  which gives regularity, and it equals \(2\) on simple roots. To see that \(\lambda\) is
  fixed, the action of \(\theta\) on the root datum
  (`exists_rootDatumEquiv_of_torusCompatibleIso`) preserves the base, and
  `positiveCorootSum_coweightMap` applies.
- `pos_iff_height`: let \(\nu\) be regular and pair nonnegatively with \(\Delta\). Then a
  root pairs positively with \(\nu\) exactly when its height is positive. This follows by
  writing the root as an integer combination of simple roots whose coefficients all have
  the same sign.
- `parabolic_eq_of_dominant`: two such cocharacters have the same dynamic parabolic. By
  `pos_iff_height`, each root pairs positively with both or with neither. Part 2 of
  `regularCocharacterBorel` then gives equal parabolics.
- `sum_mem_nonneg`: if \(\nu\) pairs nonnegatively with \(\Delta\), then \(e\) lies in the
  nonnegative weight span of \(\nu\).
- `dominant_of_mem`: conversely, if \(e\) lies in the nonnegative weight span of \(\nu\),
  then \(\nu\) pairs nonnegatively with \(\Delta\). Suppose \(\langle b,\nu\rangle<0\) for
  some \(b\in\Delta\). Then \(X_b=e-\sum_{a\ne b}X_a\) lies in the sum of the weight spaces
  of weights other than \(b\). Independence of the weight spaces
  (`isInternal_weightSpace_of_isSplitTorus`) gives \(X_b=0\), which contradicts
  `rootVector_ne_zero`.
- `fixes_sum`: the differential of \(\theta\) fixes \(e\), because \(\theta\) permutes the
  pinned simple root vectors (`θ.rootVector_eq`).

## The converse direction

`converse`: let \(y\in J(K)\), and let \(n=i(y)\) act on \(T\) by \(w\). Since
`i ≫ θ = i` (`FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed`), the point \(n\)
is fixed by \(\theta\). Hence \(\operatorname{int}(n)\) commutes with \(\theta\)
(`innerIso_hom_comp`). Combining this with the square `θ.square` relating \(\theta\) and
\(\theta_T\) shows that the two composites \(w\theta_T\) and \(\theta_Tw\), followed by the
inclusion of \(T\), are equal. The inclusion is a monomorphism, so
`FixedLeviCentralizerProof.cancel_mono_hom` and `groupHom_injective` give
\(w\theta_T=\theta_Tw\).

## The forward direction

`forward`: let \(x\in G(K)\) act on \(T\) by \(w\), and suppose \(w\theta_T=\theta_Tw\).

1. **The group \(J\).** By `FixedTorusCentralizer.isConnectedReductive_of_isConnectedFixed`
   the group \(J\) is connected reductive. Here the hypothesis \(\theta^m=1\) and
   characteristic zero are used. The map `i` is a closed immersion: it is an open immersion
   into the fixed subgroup scheme, which is closed
   (`endomorphismFixedSubgroup_isClosedRepresentable`). An open subgroup is closed
   (`FieldOpenSubgroup.isClosed_range`).
2. **Two cocharacters.** Let \(\lambda\) come from `exists_regular_fixed_dominant`, and
   put \(\lambda_1=w\lambda\). By `regular_comp`, \(\lambda_1\) is regular, and it is fixed
   by \(\theta_T\) because \(w\) commutes with \(\theta_T\). Both cocharacters of \(G\)
   are fixed by \(\theta\), so they lift to cocharacters \(\chi_0,\chi_1\) of \(J\)
   (`FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed`).
3. **A maximal torus of \(J\).** `exists_torus` gives a split maximal torus \(S\) of \(J\)
   inside \(T\) through \(\chi_0\), with \(Z_G(S)=T\). By `exists_factor`, \(\chi_1\) also
   factors through \(S\). By `regular_of_factor`, both factored cocharacters are regular for
   \(S\).
4. **Borel subgroups of \(J\).** Part 1 of `regularCocharacterBorel` shows that the
   dynamic parabolics \(P_J(\chi_0)\) and \(P_J(\chi_1)\) are Borel subgroups of \(J\).
   They are represented by `Dynamic.Affine.parabolicHom`, and both contain \(S\)
   (`range_le_parabolic`). By `weylBorelSimplyTransitive` in \(J\) there is
   \(a\in N_J(S)(K)\) conjugating \(P_J(\chi_0)\) to \(P_J(\chi_1)\). Hence
   \(P_J(\chi_0)=P_J(\operatorname{int}(a^{-1})\circ\chi_1)\) by `smul_parabolic` and
   `SubgroupFunctor.basePoint_smul_range`.
5. **The image of \(a\) normalizes \(T\).** Put \(g=i(a)\). Then \(g\) normalizes the
   torus \(S\) of \(G\) (`innerIso_hom_comp`), so it fixes \(Z_G(S)=T\) under conjugation
   (`smul_torusCentralizer`). By `stabilizer_range_eq_normalizerPoints`, \(g\) acts on
   \(T\) by some automorphism \(\tau\). So \(n=g^{-1}x\) acts on \(T\) by \(\tau^{-1}w\)
   (`isNormalizingPoint_inv_mul_of_transporters`). Put \(\mu=\tau^{-1}w\lambda\). By
   `regular_comp`, \(\mu\) is regular, and conjugating by \(n\) carries the cocharacter
   \(\lambda\) of \(G\) to \(\mu\).
6. **\(\mu\) is dominant.** By `sum_mem_nonneg`, \(e\) lies in the nonnegative weight span
   of \(\lambda\), so it lies in the Lie algebra of \(P_G(\lambda)\)
   (`mem_nonnegativeWeightSpan_iff_mem_parabolic`). By `exists_lie_lift` and `fixes_sum`,
   \(e\) comes from a tangent vector \(z\) of \(J\). Since `i` is a closed subgroup,
   \(z\in P_J(\chi_0)\) (`Dynamic.parabolic_eq_comap_of_isClosedSubgroup`). By step 4, this
   gives \(z\in P_J(\operatorname{int}(a^{-1})\circ\chi_1)\). Map to \(G\)
   (`Dynamic.parabolic_le_comap`). The cocharacter
   \(i\circ\operatorname{int}(a^{-1})\circ\chi_1\) of \(G\) is
   \(\operatorname{int}(n)\circ\lambda\), which is \(\mu\) followed by the inclusion of
   \(T\). Hence
   \(e\in\operatorname{Lie}P_G(\mu)\). So \(e\) lies in the nonnegative weight span of
   \(\mu\), and \(\mu\) is dominant by `dominant_of_mem`.
7. **Conclusion.** By `parabolic_eq_of_dominant`, \(P_G(\mu)=P_G(\lambda)\), so \(n\)
   normalizes the Borel subgroup \(P_G(\lambda)\) of \(G\). This Borel subgroup contains
   \(T\), by part 1 of `regularCocharacterBorel` and `range_le_parabolic`. Clause 3 of
   `weylBorelSimplyTransitive` in \(G\) then puts \(n\) in the centralizer of \(T\). Since
   \(x=gn\), the point \(g=i(a)\) acts on \(T\) by \(w\), and \(y=a\) is the required
   point.

## The theorem

`diagramPinnedNormalizer` combines the two directions: `forward` gives the implication from
the first condition to the second, and `converse` gives the other, using
`FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed`.
