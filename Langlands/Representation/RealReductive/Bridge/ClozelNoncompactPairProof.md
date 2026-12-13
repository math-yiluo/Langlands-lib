# Proof of comparison of Harish-Chandra pairs for U(n−1,1)

`Langlands.RealReductive.Bridge.clozelNoncompactPair` proves `ClozelNoncompactPairStatement`. The equality `clozelNoncompactUnitary_maximalCompact` gives the compact isomorphism by retaining the underlying group elements.

The zero group is the whole group, so `zeroReductive_lieAlgebra_eq` identifies the two real Lie algebras as subalgebras of the matrix algebra. Express the complex compact Lie algebra as the span of the real skew-adjoint directions. This description allows transport across that equality, since both realizations use the same positive involution. Now `harrisZeroLieEquiv` gives the complex Lie isomorphism and `harrisZeroLieHom_mem_compactLie_iff` identifies the compact subalgebras. The formula on simple tensors follows from complexification of the matrix inclusion. On these tensors each compact adjoint action is conjugation, which commutes with complex scalar multiplication. Additivity gives equivariance on every tensor.

The comparison identifies the data entering the Euler–Poincaré trace in Clozel (1991), §3.4, printed p. 118, Corollary 3.11. The paired statement records the source.
