# Conjugate duality for a centered special block

This construction supplies the conjugate-linear isomorphism used in
`ConjugateKernels` for a class of Weil–Deligne pairs in the nonarchimedean
normalizing factors of AGIKMS v3, §1.7 and Theorem 1.8.1.

Write $\nu$ for the real-valued norm character. In the convention of
`WeilDeligneRepresentation.specialBlock`, the $m$ weights of $S_m$ start
at $1$ and end at $\nu^{m-1}$ when $m>0$. For a unitarizable Weil
representation $\sigma$, `centeredBlock` is
$$
(\sigma\otimes\nu^{(1-m)/2})\otimes S_m .
$$
The twist uses the common-closure spectral character, including the base
degree on the fixing subgroup. `centering_square` expands its exponential
formula and proves $\overline{\chi}\chi=\nu^{1-m}$ for this twist.

For the general character satisfying that identity,
`ConjugatePairEquiv.centered` uses a positive invariant inner product on
$\sigma$ to construct the conjugate-linear Riesz isomorphism. Its
invariance and the character identity give an intertwiner from
$\rho=\sigma\otimes\chi$ to $\nu^{1-m}\otimes\rho^\vee$. On $S_m$,
coordinate conjugation commutes with both the real action and the
raising operator. Tensoring the two maps gives a conjugate-linear pair
isomorphism. The inverse of `Blocks.blockDualEquiv` identifies its target
with the dual of the original block, accounting for the negative transpose
of monodromy.

`centeredBlock.conjugateDual` specializes this argument for every common
closure intermediate field and every length, including the zero block.
The hypothesis concerns unitarizability of the original Weil factor
$\sigma$. A decomposition into such blocks for a particular parameter
would require separate justification.
