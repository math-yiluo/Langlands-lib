# Nonzero intertwiners between a metaplectic tensor product and the relative induction

This module is one step of the proof of relation (5.3) of Kaplan–Lapid–Zou, Proposition 5.2(4)
(Represent. Theory 27 (2023)), for the Kazhdan–Patterson covers of \(GL_r\). Let \(\tau_C\) be a
metaplectic tensor product of block representations \(X_i\) on a covered coarse Levi, and \(R\)
the relative normalized induction of a metaplectic tensor product \(\tau_B\) on the covered fine
Levi of a refinement. Under the power comparison hypotheses of the Setting and Result 8 below:
if each \(X_i\) is irreducible and embeds in the normalized block induction \(IS_i\), the module
produces a nonzero intertwiner \(\tau_C\to R\); if every \(X_i\) is a quotient of \(IS_i\), it
produces a nonzero intertwiner \(R\to\tau_C\); this direction does not assume the \(X_i\)
irreducible. The argument restricts to
determinant-power subgroups, as Mezo does for metaplectic tensor products (Pacific J. Math. 215
(2004)). Its route through equivalences of powers is internal to the Library.

## Setting

Let \(F\) be a non-archimedean local field and \(n\) a natural number with \(n\ne0\) in \(F\)
(`hn`). Fix a faithful character \(\varepsilon\) of \(\mu_n(F)\) (a `FaithfulCoefficientCharacter`);
"genuine" below means that the coefficients \(\mu_n(F)\) act through \(\varepsilon\), and the
metaplectic tensor products below are genuine for this \(\varepsilon\). Fix the
Kazhdan–Patterson type covers `G s` (the cocycles `K s` twisted by `determinantTwist H c`),
a nonempty block shape \(B\) of \(r\) (`hB : 0 < B.length`, an explicit hypothesis of every
result below that involves \(q\) or \(T(X)\)) with a refinement \(S\) and the flattened shape
\(C\) = `B.flatten S`.
Fix map data `m`, `mᵢ`, `m₀` for the block Levi cocycles of \(B\), \(S_i\) and \(C\), with trivial
comparison cochains. Write

- \(M\) = `leviPreimage B σ` for the covered coarse Levi, \(N\) = `coveredLeviPowerSubgroup B n σ`
  for its determinant-power subgroup and \(Z\) = `coveredLeviAmbientCenter B σ` for the ambient
  centre in \(M\);
- \(R\) = `(refinedCoveredInductionFunctor B S σ (D r) hn).obj τB.obj`, a smooth representation
  of \(M\), for a metaplectic tensor product \(\tau_B\) of the irreducible family `α` on the
  covered fine Levi, for a character \(\omega\) of the centre of the ambient cover;
- \(IS_i\) for the normalized induction of \(\tau_{S,i}\) to the cover of \(GL_{B_i}\), where
  \(\tau_{S,i}\) is a metaplectic tensor product of the nested family `nestedRankRep B S K H c ε D α i`;
- \(\hat N=\prod_i N_i\) for the product of the blockwise determinant-power preimages
  `powerFactorPreimage B n κ H c i` and \(q\) = `coarsePowerQuotient` \(:\hat N\to N\), which is
  surjective because \(B\) is nonempty (`coarsePowerQuotient_surjective`, through
  `localAmbientPowerPresentation`; for the empty shape at rank zero and nontrivial coefficients
  the source is trivial and the target is the coefficient group, so surjectivity fails);
- \(T(X)\) = `coveredLeviBlockPowerTensor B n σ hn (D r) ε κ H c m hA _ hB X`, the block tensor
  product of the \(X_i\) as a representation of \(N\), and \(\tau_C\) a metaplectic tensor product
  of the \(X_i\) for the same \(\omega\) (`IsGenuineMetaplecticTensorProduct`): it is irreducible,
  the centre acts through \(\omega\), and some intertwiner \(T(X)\to\tau_C|_N\) is nonzero.

## Results

1. `Clifford.exists_intertwining_of_restriction_of_le_ker` (generic). Let \(N\) be a normal
   subgroup of finite index of a group \(G\) that contains every commutator, and \(Z\) a subgroup.
   Let \(\rho\), \(\sigma\) be complex representations of \(G\) on which \(Z\) acts by the same
   character, with \(\rho\) isomorphic to its twist by every character trivial on \(Z\sqcup N\).
   A nonzero intertwiner \(\rho|_N\to\sigma|_N\) gives a nonzero intertwiner \(\rho\to\sigma\).
2. `Clifford.exists_intertwining_of_restriction_of_le_ker_symm` (generic). Under the same
   hypotheses, a nonzero intertwiner \(\sigma|_N\to\rho|_N\) gives a nonzero intertwiner
   \(\sigma\to\rho\).
3. `Clifford.exists_intertwiningMap_ne_zero_of_piEquiv` (generic). If \(\rho^k\) and
   \(\sigma^c\) are equivalent with \(c>0\), every representation \(\tau\) with a nonzero
   intertwiner \(\tau\to\sigma\) has a nonzero intertwiner \(\tau\to\rho\).
4. `Clifford.exists_intertwiningMap_ne_zero_of_piEquiv_symm` (generic). Under the same
   hypotheses, a nonzero intertwiner \(\sigma\to\tau\) gives a nonzero intertwiner
   \(\rho\to\tau\).
5. `coveredLeviBlockPowerTensor_coarsePowerQuotient`. For the nonempty shape \(B\) (`hB`) and
   \(y\in\hat N\), \(T(X)\) acts by \(q(y)\) as the external tensor product of the \(X_i\) acts
   by the coordinates of \(y\).
6. `blockPowerTensorDescent` (definition) and `blockPowerTensorDescent_apply`. For the nonempty
   shape \(B\) (`hB`) and a representation \(\rho\) of \(N\), an intertwiner from the external
   tensor product \(\boxtimes_i X_i|_{N_i}\) to \(\rho\circ q\) is an intertwiner
   \(T(X)\to\rho\) with the same linear map.
7. `blockPowerTensorPullback` (definition). Conversely, for the nonempty shape \(B\) (`hB`), an
   intertwiner \(T(X)\to\rho\) is an intertwiner \(\boxtimes_i X_i|_{N_i}\to\rho\circ q\) with
   the same linear map.
8. `exists_intertwiningMap_refinedInduction_ne_zero_of_injective`. Assume the hypotheses of
   `exists_refinedInduction_piEquiv_blockInduction`: \(r>0\), the torus law `hG`, skew-symmetry `hskew`
   and the radical condition `hrad` for `H`, the metaplectic data `hτS` and `hτB`, the
   irreducibility `hα` and the compatibility `RefinedPowerCentralCompatible`. Let the \(X_i\) be
   irreducible, with \(\tau_C\) a metaplectic tensor product of them for \(\omega\). Given
   injective intertwiners \(\iota_i:X_i\to IS_i\), some intertwiner \(\tau_C\to R\) is nonzero.
9. `exists_intertwiningMap_refinedInduction_ne_zero_of_surjective`. Under the same hypotheses,
   without irreducibility of the \(X_i\), surjective intertwiners \(p_i:IS_i\to X_i\) give a
   nonzero intertwiner \(R\to\tau_C\).

## Proofs

1. `Clifford.exists_twist_intertwining_of_finiteIndex` gives a character \(\chi\) trivial on
   \(N\) and a nonzero intertwiner \(t:\rho\to\chi\otimes\sigma\).
   `Clifford.twist_eq_one_of_intertwining` shows \(\chi\) is trivial on \(Z\), so
   \(\chi^{-1}\) is trivial on \(Z\sqcup N\). The linear map of \(t\) is an intertwiner
   \(\chi^{-1}\otimes\rho\to\sigma\). Compose it with an equivalence
   \(\rho\simeq\chi^{-1}\otimes\rho\).
2. The same with the roles exchanged: \(t:\sigma\to\chi\otimes\rho\), followed by the inverse of
   an equivalence \(\rho\simeq\chi\otimes\rho\).
3. Pick \(x\) with \(u(x)\neq0\). Composing \(u\) with the inclusion of the first factor of
   \(\sigma^c\) and the inverse equivalence gives a map \(w:\tau\to\rho^k\) with \(w(x)\neq0\).
   Some coordinate of \(w(x)\) is nonzero; that coordinate projection of \(w\) is the map.
4. Pick \(y\) with \(u(y)\neq0\). Let \(w:\rho^k\to\tau\) be \(u\) composed with the
   equivalence and the projection to the first factor of \(\sigma^c\). Then \(w\) is nonzero at
   the preimage of \(y\) in the first factor. That vector is the sum of its coordinates, so
   \(w\) is nonzero on some factor \(\rho\).
5. This is `coveredLeviBlockPowerTensor_apply`, because \(q(y)\) is the image of the power
   presentation.
6. By 5, the linear map intertwines \(T(X)\circ q\) with \(\rho\circ q\).
   `Clifford.compIntertwiningMapEquivOfSurjective` descends it along the surjective \(q\).
7. By 5, directly.
8. `exists_refinedInduction_piEquiv_blockInduction` gives an equivalence between \(k\) copies of
   \((R|_N)\circ q\) and \(c\) copies of \(\boxtimes_iIS_i|_{N_i}\), where \(c\) is the index
   of the ambient centre together with the image of the power tuples in the covered fine Levi.
   This index is finite (`finiteIndex_sup_range_fineLeviPowerMap`), so \(c>0\). The tensor
   product of the restricted \(\iota_i\) is injective (`FiniteTensor.piTensorMap_injective`). Its
   domain contains the nonzero vector at which the intertwiner \(T(X)\to\tau_C|_N\) of the
   metaplectic datum does not vanish, so this tensor product is nonzero. Result 3 gives a nonzero
   intertwiner \(\boxtimes_iX_i|_{N_i}\to(R|_N)\circ q\), and 6 makes it a nonzero intertwiner
   \(T(X)\to R|_N\). The external tensor product of the \(X_i\) is irreducible
   (`isIrreducible_blockCoverExternal`). `Clifford.exists_intertwining_comp_subtype` then
   gives a nonzero intertwiner \(\tau_C|_N\to R|_N\). Its other inputs are the irreducible
   \(\tau_C\), the two maps out of \(T(X)\), and the block-cover lifts with
   `exists_coveredLeviBlockPowerTensor_eq` and `coveredLeviBlockPowerTensor_conj`. Finally
   apply 1 with \(\rho=\tau_C\) and \(\sigma=R\). Here \(Z\) acts on \(\tau_C\) through
   \(\omega\) by the metaplectic datum and on \(R\) through \(\omega\) by
   `refinedCoveredInduction_apply_of_mem_coveredLeviAmbientCenter`. Twist invariance of
   \(\tau_C\) is `nonempty_equiv_twist_of_le_ker`, which uses that \(\tau_C\) is genuine for the
   faithful \(\varepsilon\). The subgroup \(N\) has finite index (`coveredLeviPowerSubgroup_finiteIndex`,
   from \(n\ne0\) in \(F\)) and contains all commutators
   (`commutatorElement_mem_coveredLeviPowerSubgroup`).
9. The equivalence and \(c>0\) are as in 8. The tensor product of the restricted \(p_i\) is
   surjective (`FiniteTensor.piTensorMap_surjective`). Composing it with the pullback (7) of the
   nonzero intertwiner of the metaplectic datum gives a nonzero intertwiner
   \(\boxtimes_iIS_i|_{N_i}\to(\tau_C|_N)\circ q\). Result 4 gives a nonzero intertwiner
   \((R|_N)\circ q\to(\tau_C|_N)\circ q\), which descends along \(q\)
   (`Clifford.compIntertwiningMapEquivOfSurjective`) to a nonzero intertwiner
   \(R|_N\to\tau_C|_N\). Result 2 with \(\rho=\tau_C\) and \(\sigma=R\) finishes, with the same
   inputs as in 8.
