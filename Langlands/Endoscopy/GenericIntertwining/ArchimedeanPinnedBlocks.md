# Signed GL substitutions and the pinning

The change of Levi in AGIKMS §1.7 uses representatives determined by
splittings. The signed permutation of GL factors in §2.5 is expressed
on representations. To pass between the matrix and representation
conventions we compare `ClassicalTits.BlockMap.act` and the substitutions
of `ArchimedeanGLSigned`. This is a calculation on GL products, valid for
every signed block map. It does not assert that every map is realized in
a given classical group.

For $B$ from cuts $c$ to cuts $d$, the index `B.perm j` is the source
label supplying target label $j$. Thus `forward` is the inverse of
`B.perm`. The equalities `widths` and `read_eq` identify the transport
of a family of GL matrices by `permuteBlocks` with `B.read`, including
the casts of matrix sizes.

Write $J_j$ for `pin B F j`, the identity on an unflipped block and the
signed antidiagonal matrix on a flipped block. `Unpins` says that the
pinned substitution at $j$ is $g\mapsto J_j\alpha_j(g)J_j^{-1}$, where
$\alpha_j$ is the group argument of the specified `BlockChange`.
`real_unpins`, `complex_unpins` and `unitary_unpins` prove this for the
real and complex inverse transpose and the complex conjugate inverse
transpose, respectively, with arbitrary target twist exponents. The
exponents only affect the characters. The proof unfolds `glTwist_apply`
and compares the entrywise automorphism and inverse transpose.

The pinned substitution is an involution in each block. Together with
`read_eq` this gives `act_surjective`. Applying that involution twice
also gives the pullback identity `Unpins.act`

$$
 \alpha_j((B.\mathrm{act}\ x)_j)=J_j^{-1}(B.\mathrm{read}\ x)_jJ_j.
$$

This places the fixed change of basis on the source of the pullback.
