# Weyl cosets for the Harris signatures

The permutation model has a copy of \(S_n\) at each real place. For the
diagonal torus in the complex group, a normalizing matrix permutes the
coordinate lines, and the kernel of this permutation action is the torus.
In a unitary factor the normalizer can only permute lines of the same
Hermitian sign, and each permutation preserving the signs is realized by a
permutation matrix. Thus the definite places impose no constraint. At the
distinguished place the unique negative line is the last coordinate. The
Lean subgroup `harrisSignatureWeylSubgroup` is its stabilizer, and
`mem_harrisSignatureWeylSubgroup_iff` verifies the sign-block condition in
these coordinates.

The type `HarrisWeylQuotient` uses right cosets. Inversion identifies it with
the left coset type, which is equivalent to the orbit of the last coordinate
under evaluation at the distinguished place. A swap with any given
coordinate shows that this orbit is all of `Fin n`. The proof of
`HarrisWeylQuotientCardStatement` transports the cardinality across these
equivalences.

This is the permutation calculation for the Weyl cosets used in Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §3, printed p. 659. The real signatures are described
on printed p. 655. Source identifier `kottwitz-1992-lambda-adic-simple-shimura`,
SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
[Original article](https://doi.org/10.1007/BF02100620)
