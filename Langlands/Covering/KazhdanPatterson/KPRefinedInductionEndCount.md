# Endomorphisms of the relative induction on the determinant-power subgroup

This module is one step of the proof of relation (5.3) of Kaplan–Lapid–Zou, Proposition 5.2(4)
(Represent. Theory 27 (2023)), for the Kazhdan–Patterson covers of \(GL_r\). Let \(\tau_B\) be a
metaplectic tensor product on a covered fine Levi. The module bounds the endomorphisms of the
restriction of its relative normalized induction \(R\) to the determinant-power subgroup of the
covered coarse Levi. It then shows that an irreducible genuine representation \(\tau_C\) of the
covered coarse Levi with nonzero intertwiners \(\tau_C\to R\) and \(R\to\tau_C\) is isomorphic to
\(R\). The count restricts to determinant-power subgroups, as Mezo does for metaplectic tensor
products (Pacific J. Math. 215 (2004)). Its route through equivalences of powers is internal to
the Library.

## Setting

Let \(F\) be a non-archimedean local field and \(n\) a natural number with \(n\ne0\) in \(F\)
(`hn`). Fix a faithful character \(\varepsilon\) of \(\mu_n(F)\) (a `FaithfulCoefficientCharacter`);
"genuine" below means that the coefficients \(\mu_n(F)\) act through \(\varepsilon\). Fix the
Kazhdan–Patterson type covers `G s` (the cocycles `K s` twisted by `determinantTwist H c`),
a nonempty block shape \(B\) of \(r\) (`hB : 0 < B.length`; the power maps \(\varphi\) and \(q\)
below are only defined for nonempty shapes) with a refinement \(S\) and the flattened shape
\(C\) = `B.flatten S`.
Fix map data `m`, `mᵢ`, `m₀` for the block Levi cocycles of \(B\), \(S_i\) and \(C\), with trivial
comparison cochains. Write

- \(M\) = `leviPreimage B σ` for the covered coarse Levi, \(N\) = `coveredLeviPowerSubgroup B n σ`
  for its determinant-power subgroup and \(Z\) = `coveredLeviAmbientCenter B σ` for the ambient
  centre in \(M\);
- \(L\) = `leviPreimage C σ` for the covered fine Levi, \(Z_L\) for its ambient centre, \(Q\) for
  the power tuples of the product of the covered refined Levis \(M_i\) and
  \(\varphi\) = `fineLeviPowerMap` \(:Q\to L\);
- \(R\) = `(refinedCoveredInductionFunctor B S σ (D r) hn).obj τB.obj`, a smooth representation
  of \(M\);
- \(IS_i\) for the normalized induction of \(\tau_{S,i}\) to the cover of \(GL_{B_i}\);
- \(\hat N\) for the product of the blockwise determinant-power preimages and
  \(q\) = `coarsePowerQuotient` \(:\hat N\to N\), which is surjective
  (`coarsePowerQuotient_surjective`; this uses `hB`, and fails for the empty shape at rank zero
  with nontrivial coefficients).

## Results

1. `Aubert.General.normalizedInductionFunctor_apply_of_mem_center` (generic). Let \(P=MU\) be a
   semidirect decomposition in a locally compact non-archimedean group \(G\), with \(U\) closed in
   \(G\) (the normalized induction and its half modulus are defined for closed \(U\)). Let \(m\in M\) be
   central in \(G\) and act on a smooth representation \(A\) of \(M\) by a scalar \(a\). Then
   \(m\) acts on the normalized induction of \(A\) by \(a\).
2. `refinedCoveredInduction_apply_of_mem_coveredLeviAmbientCenter`. Suppose the centre of the
   ambient cover acts on a smooth representation \(A\) of \(L\) through a character \(\omega\).
   Then every \(z\in Z\) acts on the relative normalized induction of \(A\) by
   `coveredLeviCenterCharacter B σ ω z`.
3. `nonempty_equiv_twist_of_le_ker`. Assume \(r>0\), the fixed map data `m` for the block Levi
   cocycle of \(B\), the torus law `hG`, that \(H\) is skew-symmetric (`hskew`) and that its
   radical is the \(n\)-th powers (`hrad`). Then a genuine representation of \(M\), that is, one on
   which the coefficients act through the faithful character \(\varepsilon\), is isomorphic to its
   twist by every character \(\chi\) of \(M\) with \(Z\sqcup N\le\ker\chi\).
4. `refinedInduction_piEquiv_blockInduction_of_piEquiv`. Suppose \(k\) copies of
   \(\tau_B\circ\varphi\) are equivalent to \([L:Z_L\sqcup\varphi(Q)]\) copies of the restriction
   to \(Q\) of the external tensor product of the \(\tau_{S,i}\). Then \(k\) copies of
   \((R|_N)\circ q\) are equivalent to \([L:Z_L\sqcup\varphi(Q)]\) copies of
   \(\boxtimes_i IS_i|_{N_i}\).
5. `pos_of_piEquiv_refinedExternal`. If the \(\tau_{S,i}\) are irreducible, the number \(k\) in an
   equivalence as in 4 is positive.
6. `finiteDimensional_finrank_end_refinedInduction_restriction_eq`. For a smooth representation
   \(A\) of \(L\) and the nonempty shape \(B\) (`hB`), suppose the endomorphisms of the pullback
   along \(q\) of the restriction to \(N\) of its relative induction form a finite-dimensional
   space. Then so do the endomorphisms of the restriction itself, and the two dimensions are
   equal.
7. `finiteDimensional_finrank_end_refinedInduction_restriction_le`. Assume the hypotheses of
   `exists_piRepresentation_equiv_metaplecticTensor_comp` and the compatibility
   `RefinedPowerCentralCompatible`. Assume also that each \(IS_i\) is irreducible and that the
   centre of the cover of \(GL_{B_i}\) acts on it through the character \(\omega_{S,i}\) of
   \(\tau_{S,i}\). Then \(\mathrm{End}_N(R|_N)\) is finite-dimensional of dimension at most
   \([M:Z\sqcup N]\).
8. `refinedInductionEquivOfNeZero` (definition). Under the hypotheses of 7, let \(\tau_C\) be an
   irreducible genuine representation of \(M\) and let \(f:\tau_C\to R\) and \(g:R\to\tau_C\) be
   nonzero intertwiners. The definition is \(f\) as an equivalence of representations
   \(\tau_C\simeq R\).

## Proofs

1. A function \(f\) in the induced space satisfies
   \(f(xm)=f(mx)=\delta_P^{1/2}(m)\,A(m)f(x)\), since \(m\) is central and lies in the Levi. Here
   \(\delta_P^{1/2}(m)=1\) by `closedHalfCharacter_eq_one_of_mem_center`.
2. The relative induction is the pullback of \(A\) along `subgroupOfContinuousEquiv`, followed
   by the normalized induction for `refinedCoveredDecomposition`. The element \(z\) lies in the
   fine Levi, is central in \(M\), and acts on the pullback of \(A\) by \(\omega\). Apply 1.
3. Apply `Clifford.nonempty_equiv_twist_of_separating` to the family
   `blockScalarTwist B c κ H σ ε`. Every member is trivial on \(Z\)
   (`blockScalarTwist_eq_one_of_mem_center`) and on \(N\) (`blockScalarTwist_eq_one_of_mem_power`).
   Together they separate \(Z\sqcup N\) (`mem_sup_of_blockScalarTwist_eq_one`); this separation
   uses that \(\varepsilon\) is injective, and the result does not hold without faithfulness. The
   representation is isomorphic to each of these twists by
   `nonempty_equiv_twist_blockScalarTwist`.
4. The proof of `exists_refinedInduction_piEquiv_blockInduction`, starting from the given
   equivalence. Pull it back along `blockPowerLeviToRefinedPower`, induce it with
   `Induction.smoothInducedTwistCompPiEquiv`, and compose with `refinedInductionPowerTwistEquiv`
   and `blockInductionPowerTwistEquiv`.
5. The external tensor product of the \(\tau_{S,i}\) is irreducible
   (`isIrreducible_refinedExternal`), hence nonzero. The index \([L:Z_L\sqcup\varphi(Q)]\) is
   finite (`finiteIndex_sup_range_fineLeviPowerMap`), hence nonzero. For \(k=0\), the
   equivalence would identify a nonzero product of copies of a nonzero space with a zero space.
6. Since \(q\) is surjective (this is where `hB` enters),
   `Clifford.compIntertwiningMapEquivOfSurjective` gives a linear equivalence between the
   endomorphisms of \(R|_N\) and those of \((R|_N)\circ q\): composing with \(q\) keeps the
   underlying linear map, and an endomorphism of the pullback commutes with every element of
   \(N\) because each has a preimage under \(q\). Finite dimensionality and the dimension transfer
   along this equivalence.
7. Let \(c=[L:Z_L\sqcup\varphi(Q)]\). Obtain \(k\) and an equivalence from
   `exists_piRepresentation_equiv_metaplecticTensor_comp`; then \(k>0\) by 5, and 4 gives the
   second equivalence with the same \(k\). Write \(G_i\) for the cover of \(GL_{B_i}\) and
   \(\hat Z=\prod_i Z(G_i)\) for the product of the centres of the full block covers. Each
   \(Z(G_i)\) lies in the covered refined Levi \(M_i\), so \(\hat Z\) is also a subgroup of
   \(\prod_i M_i\) (in Lean, the `subgroupOf` of `Subgroup.pi Set.univ` of the centres in
   `Subgroup.pi Set.univ Mᵢ`). `Clifford.finiteDimensional_finrank_end_of_piEquiv`
   turns the two equivalences into \(k^2 d=c^2 b\) and \(k^2E=c^2a\), where
   - \(d=\dim\mathrm{End}_Q(\tau_B\circ\varphi)\le c\) by
     `finiteDimensional_finrank_end_fineLeviPowerMap_le`;
   - \(b=\dim\mathrm{End}_Q\) of the restricted external tensor product of the \(\tau_{S,i}\),
     which equals \([\prod_iM_i:\hat Z\sqcup Q]\) (with \(\hat Z\) viewed in \(\prod_iM_i\)) by
     `finiteDimensional_finrank_end_refinedExternal_eq`;
   - \(a=\dim\mathrm{End}_{\hat N}(\boxtimes_iIS_i|_{N_i})\le[\prod_iG_i:\hat Z\sqcup\hat N]\) by
     `finiteDimensional_finrank_end_blockPowerExternal_le`, with countable dimension from
     `localSplit_rank_le_aleph0`. This index is at most \(b\) by
     `index_sup_blockCoverPowerSubgroup_le`;
   - \(E\) is the dimension for \((R|_N)\circ q\), equal to \(\dim\mathrm{End}_N(R|_N)\) by 6.

   From \(k^2Eb=c^2ab=k^2da\) we get \(Eb=da\le db\), so \(E\le d\) because \(b>0\). Finally
   \(d\le c\le[M:Z\sqcup N]\) by `index_sup_range_fineLeviPowerMap_le`.
8. Apply `Clifford.equivOfFinrankRestrictionEndLe` with the normal subgroup \(N\), which contains
   all commutators (`commutatorElement_mem_coveredLeviPowerSubgroup`), and the subgroup \(Z\). The
   centre \(Z\) acts on \(R\) by a character (2, with the central character of \(\tau_B\)), and
   \(\tau_C\) is invariant under twists trivial on \(Z\sqcup N\) (3). The bound comes from 7.
