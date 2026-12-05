# Endomorphisms of a covered fine Levi representation on the power tuples

This module bounds the dimension of the endomorphism space of an irreducible genuine
representation of a covered fine Levi subgroup after restriction to the image of the power
tuples. The bound is an index. It also compares this index with the corresponding index in the
covered coarse Levi subgroup.

## Setting

Fix the Kazhdan–Patterson type covers `G s` (the cocycles `K s` twisted by `determinantTwist H c`),
write \(\sigma\) for the cover of \(GL_r\), and fix a block shape \(B\) of \(r\) with a refinement
\(S\) and the flattened shape \(C\) = `B.flatten S`. Let `m` be map data identifying the block
Levi cocycle of \(B\) with the cocycle of \(G_r\). Write

- \(L\) = `leviPreimage C σ` for the covered fine Levi and \(Z\) = `coveredLeviAmbientCenter C σ`
  for its ambient centre (the elements of \(L\) central in the whole cover);
- \(M\) for the product of the covered refined Levis \(M_i\) = `leviPreimage (S i) (G (B.size i))`
  and \(Q\) for the power tuples in \(M\): the tuples whose coordinates lie in the
  determinant-power preimages (`blockCoverPowerSubgroup`);
- \(\varphi\) = `fineLeviPowerMap B S K H c m hB` \(:Q\to L\);
- \(M_B\) = `leviPreimage B σ` for the covered coarse Levi, \(Z_B\) for its ambient centre and
  \(N_B\) = `coveredLeviPowerSubgroup B n σ` for its covered determinant-power subgroup.

## Results

1. `CommutatorTwistModel.normal_of_commutator_mem`: a subgroup containing every commutator \(xyx^{-1}y^{-1}\)
   is normal, since \(gng^{-1}=(gng^{-1}n^{-1})\,n\).
2. `Clifford.finiteDimensional_finrank_end_le_one`: if every endomorphism of a complex
   representation \(\rho\) is a scalar multiple of the identity, then the endomorphism space is
   finite-dimensional of dimension at most \(1\). The linear map \(a\mapsto a\cdot\mathrm{id}\)
   from \(\mathbb C\) is onto it (`LinearMap.toSpanSingleton`), and `finrank_le_one` gives the
   bound.
3. `exists_fineLeviLift_projection_eq`: every \(l\in L\) has the same image in \(GL_r(F)\) as
   the lift `fineLeviLift` of a tuple \(w\in M\). Write the image of \(l\) as the embedding of a
   fine Levi element, regroup it along \(S\) with `flattenedLeviProductEquiv`, and take for
   \(w_i\) the canonical sections of the regrouped blocks.
4. `blockCoverLift_mem_coveredLeviPowerSubgroup_iff`: the lift `blockCoverLift` of a tuple of
   block elements lies in \(N_B\) exactly when every coordinate lies in its determinant-power
   preimage. The block projection of the lift is the tuple of projections of the coordinates,
   and both conditions say that every block determinant is an \(n\)-th power
   (`mem_blockPowerQuotientMap_ker_iff`, `mem_blockCoverPowerSubgroup_iff`).
5. `mem_sup_range_fineLeviPowerMap`: if \(l\in L\) lies in \(N_B\) (through the inclusion
   \(L\le M_B\)), then \(l\in Z\varphi(Q)\). Take \(w\) as in result 3. By result 4,
   \(w\in Q\), and \(\varphi(w)\) is the lift of \(w\). The element \(\varphi(w)^{-1}l\) projects to
   \(1\), so it lies in the image of the roots of unity, which is central in the cover.
6. `index_sup_range_fineLeviPowerMap_le`: for \(n\neq0\) in \(F\),
   \[
   [L:Z\varphi(Q)]\;\le\;[M_B:Z_BN_B].
   \]
   The subgroup \(Z_BN_B\) is normal and of finite index, because \(N_B\) is
   (`coveredLeviPowerSubgroup_finiteIndex`). Its preimage under the inclusion \(L\le M_B\) is
   contained in \(Z\varphi(Q)\): write an element as \(zx\) with \(z\in Z_B\), \(x\in N_B\)
   (`Subgroup.mem_sup_of_normal_right`); then \(z\in Z\) and \(z^{-1}l\) satisfies result 5.
   The index of the preimage is \([L:L\cap Z_BN_B]\) (`Subgroup.index_comap`).
   It divides \([M_B:Z_BN_B]\) since \(Z_BN_B\) is normal
   (`Subgroup.relIndex_dvd_index_of_normal`). The index of \(Z\varphi(Q)\) divides it in turn
   (`Subgroup.index_dvd_of_le`).
7. `commutator_mem_range_fineLeviPowerMap`: if all comparison cochains `m`, `mᵢ`, `m₀` are
   trivial, every commutator of \(L\) lies in \(\varphi(Q)\). Commutators lie in the covered
   determinant-power subgroup of \(L\) (`commutatorElement_mem_coveredLeviPowerSubgroup`), which
   is contained in \(\varphi(Q)\) (`coveredLeviPowerSubgroup_le_range_fineLeviPowerMap`).
8. `finiteDimensional_finrank_end_fineLeviPowerMap_le`: let \(\tau_B\) be an irreducible
   genuine smooth representation of \(L\) on which \(Z\) acts through the character
   `coveredLeviCenterCharacter C σ ω`. If all comparison cochains are trivial and \(n\neq0\) in
   \(F\), the endomorphisms of \(\tau_B\circ\varphi\) form a finite-dimensional space with
   \[
   \dim\operatorname{End}_Q(\tau_B\circ\varphi)\;\le\;[L:Z\varphi(Q)].
   \]

## Proof of result 8

The cover is second countable (`localSplit_secondCountableTopology`), so \(\tau_B\) has countable
dimension (`Whittaker.MirabolicRigidity.rank_le_aleph0`), and the countable-dimensional Schur
lemma `countableDimensionalSchur` makes every endomorphism a scalar. Result 2 gives
\(\dim\operatorname{End}_L(\tau_B)\le1\). By result 7, \(\varphi(Q)\) contains every commutator, so
\(\varphi(Q)\) and \(Z\varphi(Q)\) are normal (result 1), and \(Z\varphi(Q)\) has finite index
(`finiteIndex_sup_range_fineLeviPowerMap`). `Clifford.finiteDimensional_finrank_restriction_end_le`
then bounds the endomorphisms of the restriction of \(\tau_B\) to \(\varphi(Q)\) by
\(1\cdot[L:Z\varphi(Q)]\). Since \(Q\to\varphi(Q)\) is surjective,
`Clifford.compIntertwiningMapEquivOfSurjective` identifies these endomorphisms with those of
\(\tau_B\circ\varphi\).

## Provenance

Kaplan–Lapid–Zou (*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Represent. Theory 27 (2023),
Proposition 5.2(4)) prove that products of genuine representations are associative. This module is
an internal step of the Library's proof of that proposition. It counts endomorphisms on
determinant-power subgroups, in the manner of Mezo's construction of metaplectic tensor products
(Pacific J. Math. 215 (2004), §4). The statements are not in the literature in this form.
