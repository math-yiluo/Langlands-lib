# Restriction of scalars on integral matrices

Let `E/F` be an extension of nonarchimedean local fields, `b` an `F`-basis
of `E` indexed by `Fin d`, and `restrictionMatrixAlgHom b m : M_m(E) → M_{md}(F)`
the restriction of scalars of `Langlands.BaseChange.CyclicInductionTransfer`
(Henniart–Herb 3.1). This module studies it on integral matrices and
produces the residue data (`IsRigidResidue`, from residues of maximal
multiplicative order) chosen for the auxiliary construction used here. That
construction follows Henniart–Herb, *Automorphic induction for GL(n)*,
Appendix A.1 (printed p. 185), who require only that the residue of `ζ`
generate the residue field of the unramified extension of degree `md`.

## Statements

* `IsIntegralBasis b`: `x ∈ O_E` exactly when all coordinates `b.repr x i`
  lie in `O_F`, and `algebraMap F E x ∈ O_E` exactly when `x ∈ O_F`.
* `restrictionMatrixAlgHom_apply`: the entry of the restriction at
  `((i, k), (j, l))` (indices read through `finProdFinEquiv`) is the
  `(k, l)` entry of the matrix in the basis `b` of multiplication by
  `Y i j`.
* For an integral basis:
  * `IsIntegralBasis.basis_mem`: the basis vectors are integral;
  * `IsIntegralBasis.leftMulMatrix_mem_iff`: the matrix of multiplication
    by `e ∈ E` is integral exactly when `e` is;
  * `IsIntegralBasis.restriction_mem_iff`: the restriction of `Y ∈ M_m(E)`
    is integral exactly when `Y` is;
  * `IsIntegralBasis.restrictionIntegral`: the induced ring homomorphism
    `M_m(O_E) → M_{md}(O_F)` (`restrictionFun`, `restrictionFun_map`,
    `restrictionIntegral_map` relate it to `restrictionMatrixAlgHom`);
  * `IsIntegralBasis.restrictionIntegral_smul`: it is `O_F`-linear.
* If `ϖ` is a uniformizer of `F` whose image `ϖ'` is a uniformizer of `E`:
  * `IsIntegralBasis.map_residue_restrictionIntegral_eq_zero_iff`: an
    integral matrix has zero residue exactly when its restriction has zero
    residue;
  * `IsIntegralBasis.orderOf_map_residue_restrictionIntegral`: the residues
    of `Z` and of its restriction have the same multiplicative order;
  * `IsIntegralBasis.exists_rigid_pair`: if the residue field of `E` has
    `q_F^d` elements and `m, d > 0`, there is `ζ ∈ M_m(O_E)` such that the
    residue of `ζ` satisfies `IsRigidResidue` with exponents
    `(q_E - 1, q_E^m - 1)` and the residue of its restriction satisfies
    `IsRigidResidue` with exponents `(q_F - 1, q_F^{md} - 1)`; moreover the
    residue of the restriction has multiplicative order `q_F^{md} - 1`.

## Proof

1. *Integrality of multiplication matrices.* The `(k, l)` entry of the
   matrix of `e` is the `k`-th coordinate of `e b_l`. If `e` is integral, so
   are `e b_l` and its coordinates. Conversely, if all `e b_l` are integral,
   then writing `1 = Σ c_l b_l` with `c_l ∈ O_F` gives
   `e = Σ c_l (e b_l) ∈ O_E`.
2. *Restriction.* By the entry formula, the restriction of `Y` is integral
   exactly when all multiplication matrices of the entries of `Y` are, hence
   exactly when `Y` is integral. The ring homomorphism properties of
   `restrictionIntegral` are checked after mapping to `F`, where they are
   those of the algebra homomorphism `restrictionMatrixAlgHom b m`.
3. *Residues.* A matrix over `O_F` has zero residue exactly when it is `ϖ`
   times an integral matrix (`exists_eq_smul_of_map_eq_zero`), and likewise
   over `O_E` with `ϖ'`. If the restriction of `Z` is `ϖ W`, then the
   restriction of `ϖ^{-1} Z` is `W`, so `ϖ^{-1} Z` is integral by step 2
   and `Z = ϖ' (ϖ^{-1} Z)`. The converse uses `O_F`-linearity. Applied to
   `Z^j - 1`, this shows that the residues of `Z` and of its restriction
   have the same `j`-th powers equal to `1`, hence the same order.
4. *Existence.* By `exists_matrix_orderOf`, there is `A ∈ M_m(k_E)` of order
   `q_E^m - 1`; let `ζ` be an entrywise lift. Then
   `isRigidResidue_of_orderOf` applies to the residue of `ζ`, and, since the
   residue of the restriction has the same order
   `q_E^m - 1 = q_F^{md} - 1`, also to the residue of the restriction.
