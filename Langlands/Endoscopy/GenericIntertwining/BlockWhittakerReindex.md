# Reordering the inducing Whittaker functional

In the GL reduction of AGIKMS v3, §§2.1–2.3, intermediate induced representations have the same blocks in different orders. The change of order on the representation space must also specify the inducing functional. For $\sigma$ a permutation of the blocks let $T_\sigma$ be `tensorReindex π σ`. Define
\[
  \mathrm{permutedDual}(\pi,\sigma,\omega)=\omega\circ T_\sigma^{-1}.
\]

The module proves that this functional is nonzero if $\omega$ is, that the identity permutation fixes it, and that applying first $\sigma$ and then $\tau$ gives exactly the functional for $\tau\sigma$. The proofs evaluate at $T_\sigma x$ or $T_{\tau\sigma}x$ using surjectivity and `PiTensorProduct.reindex_reindex`.

`permutedDual_mem` proves the Whittaker transformation law on the permuted Levi at parameter zero. Given an upper unipotent element of that Levi, pull it back along `permutedLeviEquiv`. Membership in the product unipotent subgroup follows coordinate by coordinate. The two Levi characters agree because the product of the blockwise characters is unchanged under permutation. The identity `leviTensor_reindex` now reduces the calculation on the permuted tensor to the given transformation law for $\omega$.

These are identities of the functionals themselves. In particular there is no choice of scalar at the intermediate block order.
