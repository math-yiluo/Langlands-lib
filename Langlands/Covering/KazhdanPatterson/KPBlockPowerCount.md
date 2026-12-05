# Endomorphisms of block tensor products on the power tuples

This module counts endomorphisms of external tensor products of representations of block covers
after restriction to the power tuples. On the product of the block covers it gives an upper bound
by an index. On the product of the covered refined Levis it gives the exact dimension. It also
compares the two indices.

## Setting

Fix the Kazhdan–Patterson type covers `G s` (the cocycles `K s` twisted by `determinantTwist H c`)
and a block shape \(B\) of \(r\) with a refinement \(S\). Write

- \(\hat G=\prod_iG_{B_i}\) for the product of the block covers, \(\hat Z=\prod_iZ(G_{B_i})\) for its
  tuples of central elements, and \(N_i\) = `powerFactorPreimage B n κ H c i` for the
  determinant-power preimage in \(G_{B_i}\) (the elements whose determinant is an \(n\)-th power);
- \(\hat N\) = `blockCoverPowerSubgroup B n κ H c` \(=\prod_iN_i\) for the power tuples;
- \(M_i\) = `leviPreimage (S i) (G (B.size i))` for the covered refined Levi in \(G_{B_i}\),
  \(M=\prod_iM_i\), and \(Q\) = `N̂.subgroupOf M` \(=\hat N\cap M\);
- \(\hat Z_M\) = `Ẑ.subgroupOf M` for the central tuples regarded in \(M\) (every central element of
  \(G_{B_i}\) lies in \(M_i\)).

## Definition

`refinedCenterCoordinates B S K H c : Ẑ.subgroupOf M →* ∀ i, Subgroup.center (G (B.size i)).Extension`
sends a central tuple of \(M\) to its tuple of coordinates, each an element of the centre of its
block cover.

## Results

1. `FiniteTensor.rank_piTensorProduct_le_aleph0`: a finite tensor product of complex vector
   spaces of countable dimension has countable dimension. The tensor product of chosen bases is a
   basis (`Basis.piTensorProduct`), indexed by a finite product of countable sets.
2. `Clifford.finiteDimensional_finrank_restriction_end_eq_index`: let \(N\trianglelefteq G\)
   contain every commutator, let \(Z\le G\) act on \(\rho\) through a character, with \(ZN\) normal
   of finite index, and suppose \(\rho\) is isomorphic to its twist by every character of \(G\)
   trivial on \(ZN\). If \(\dim\operatorname{End}_G(\rho)=1\), then
   \(\dim\operatorname{End}_N(\rho|_N)=[G:ZN]\), and this space is finite-dimensional. This is
   `Clifford.finrank_restriction_intertwiningMap` with \(\dim\operatorname{End}_G(\rho)=1\); the
   dimension is positive, so the space is finite-dimensional.
3. `commutator_mem_blockCoverPowerSubgroup`: every commutator of \(\hat G\) lies in \(\hat N\),
   since its block determinants are \(1=1^n\).
4. `val_mem_powerFactorPreimage`: an element of \(M_i\) in the covered determinant-power subgroup
   of \(M_i\) lies in \(N_i\). Its determinant is the product of its fine block determinants
   (`Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding`), each an \(n\)-th power.
5. `exists_mem_leviPreimage_inv_mul_mem_powerFactorPreimage`: every \(g\in G_{B_i}\) is \(mh\) with
   \(m\in M_i\) and \(h\in N_i\). By `exists_leviPreimage_determinant` there is \(m\in M_i\) with the
   determinant of \(g\); then \(m^{-1}g\) has determinant \(1\).
6. `index_sup_blockCoverPowerSubgroup_le`: if \(\hat Z_MQ\) has finite index in \(M\), then
   \[
   [\hat G:\hat Z\hat N]\;\le\;[M:\hat Z_MQ].
   \]
   The subgroup \(\hat Z\hat N\) is normal by result 3 and `CommutatorTwistModel.normal_of_commutator_mem`. By
   result 5, the map \(M\to\hat G/\hat Z\hat N\) is surjective, so the preimage of the trivial
   subgroup has index \([\hat G:\hat Z\hat N]\) in \(M\) (`Subgroup.index_comap_of_surjective`).
   That preimage contains \(\hat Z_MQ\), and indices of finite-index subgroups decrease along
   inclusions.
7. `finiteDimensional_finrank_end_blockPowerExternal_le`: let \(\rho_i\) be irreducible
   representations of countable dimension of the \(G_{B_i}\), with the centre of \(G_{B_i}\) acting
   on \(\rho_i\) through a character \(\omega_i\), and let \(n\neq0\) in \(F\). Then the endomorphisms
   of \(\boxtimes_i\,\rho_i|_{N_i}\), as a representation of \(\prod_iN_i\), form a
   finite-dimensional space of dimension at most \([\hat G:\hat Z\hat N]\).
8. `nonempty_equiv_twist_refinedExternal`: let \(\tau_{S,i}\) be genuine smooth representations of
   the \(M_i\) (`KPGenuineLeviSmoothRep`) and \(\rho_S=\boxtimes_i\tau_{S,i}\) the representation of
   \(M\) through its coordinates. Assume the torus law (the cocycle of each `G s` on pairs of
   diagonal elements is `torusPairing H c`), that \(H\) is skew-symmetric, that the radical of
   \(H\) is the group of \(n\)-th powers, and that \(n\neq0\) in \(F\); fix map data `mᵢ`
   identifying the block Levi cocycle of \(S_i\) with the cocycle of \(G_{B_i}\). Then \(\rho_S\) is isomorphic to its twist by every
   character of \(M\) trivial on \(\hat Z_MQ\).
9. `finiteDimensional_finrank_end_refinedExternal_eq_one`: if the \(\tau_{S,i}\) are irreducible,
   \(\dim\operatorname{End}_M(\rho_S)=1\).
10. `refinedExternal_apply_of_mem_center`: if the centre of \(G_{B_i}\) acts on \(\tau_{S,i}\) through
    \(\omega_i\), a central tuple \(z\) acts on \(\rho_S\) by the scalar \(\prod_i\omega_i(z_i)\), the
    character `(BaseChange.piProductCharacter ωS).comp (refinedCenterCoordinates B S K H c)`.
11. `finiteDimensional_finrank_end_refinedExternal_eq`: under the hypotheses of results 8–10,
    the endomorphisms of \(\rho_S|_Q\) form a finite-dimensional space with
    \[
    \dim\operatorname{End}_Q(\rho_S|_Q)\;=\;[M:\hat Z_MQ].
    \]

## Proofs of results 7–11

**Result 7.** Every endomorphism of each \(\rho_i\) is a scalar (`countableDimensionalSchur`), so
\(\boxtimes_i\rho_i\) is an irreducible representation of \(\hat G\)
(`FiniteTensor.isIrreducible_external`). By result 1 it has countable dimension, so its
endomorphism space has dimension at most \(1\) (Schur again and
`Clifford.finiteDimensional_finrank_end_le_one`). The tuples \(\hat Z\) act through
\(z\mapsto\prod_i\omega_i(z_i)\) (`external_apply_eq_prod_smul`). The subgroup \(\hat N\) has finite
index (`blockCoverPowerSubgroup_finiteIndex`) and contains every commutator (result 3).
`Clifford.finiteDimensional_finrank_restriction_end_le` then bounds the endomorphisms of the
restriction to \(\hat N\) by \([\hat G:\hat Z\hat N]\). The coordinate map
\(\hat N\to\prod_iN_i\) is surjective, so `Clifford.compIntertwiningMapEquivOfSurjective`
identifies these endomorphisms with those of \(\boxtimes_i\,\rho_i|_{N_i}\).

**Result 8.** Let \(N'\le M\) be the tuples whose \(i\)-th coordinate lies in the covered
determinant-power subgroup of \(M_i\) for every \(i\). It contains every commutator
(`commutatorElement_mem_coveredLeviPowerSubgroup`) and has finite index
(`coveredLeviPowerSubgroup_finiteIndex`, `Subgroup.finiteIndex_iInf`). It is contained in \(Q\)
by result 4. For a tuple \(\mu\) of fine-block unit tuples, let \(\psi_\mu\) be the product over
\(i\) of the characters `blockScalarTwist (S i) … (μ i)` of the \(M_i\), composed with the
coordinates.

- Each \(\psi_\mu\) is trivial on \(\hat Z_MN'\) (`blockScalarTwist_eq_one_of_mem_center`,
  `blockScalarTwist_eq_one_of_mem_power`).
- The family separates: if \(\psi_\mu(x)=1\) for every \(\mu\), then testing on \(\mu\) supported at
  one block (`Pi.mulSingle`) and applying `mem_sup_of_blockScalarTwist_eq_one` places each
  coordinate of \(x\) in the ambient centre of \(M_i\) times its covered determinant-power
  subgroup. Hence \(x\in\hat Z_MN'\).
- \(\rho_S\) is isomorphic to every \(\psi_\mu\)-twist. Each \(\tau_{S,i}\) is isomorphic to its
  `blockScalarTwist` twist (`nonempty_equiv_twist_blockScalarTwist`), and
  `FiniteTensorFiltration.externalCongr` with `BaseChange.twist_external_piProductCharacter`
  tensors these isomorphisms.

`Clifford.nonempty_equiv_twist_of_separating` then gives an isomorphism with the twist by every
character trivial on \(\hat Z_MN'\). A character trivial on \(\hat Z_MQ\) is one of these, since
\(N'\le Q\).

**Result 9.** \(\rho_S\) is irreducible (`isIrreducible_refinedExternal`). Each \(\tau_{S,i}\) has
countable dimension (`localSplit_secondCountableTopology`,
`Whittaker.MirabolicRigidity.rank_le_aleph0`), hence so does \(\rho_S\) by result 1. Schur and
`Clifford.finiteDimensional_finrank_end_le_one` give dimension at most \(1\). The identity is a
nonzero endomorphism, because \(\rho_S\) has a nonzero vector
(`FiniteIndexRestriction.exists_ne_zero`).

**Result 10.** By definition \(\rho_S(z)\) is the external tensor product evaluated at the
coordinates of \(z\), and `external_apply_eq_prod_smul` computes it.

**Result 11.** The subgroup \(Q\) contains every commutator of \(M\) (result 3), so \(Q\) and
\(\hat Z_MQ\) are normal. \(Q\) has finite index (`finiteIndex_refinedPowerSubgroup`), hence so does
\(\hat Z_MQ\). Result 2 applies with \(G=M\), \(N=Q\), \(Z=\hat Z_M\): the endomorphism dimension is
\(1\) by result 9, the central character is given by result 10, and the twist invariance by
result 8.

## Provenance

Kaplan–Lapid–Zou (*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Represent. Theory 27 (2023),
Proposition 5.2(4)) prove that products of genuine representations are associative. This module is
an internal step of the Library's proof of that proposition. It counts endomorphisms on
determinant-power subgroups, in the manner of Mezo's construction of metaplectic tensor products
(Pacific J. Math. 215 (2004), §4). The statements are not in the literature in this form.
