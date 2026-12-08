# Partial Euler product for an adjacent swap of a block section

Let \(\phi\) be a block section over a number field \(F\), let \(k\) be a
point of the standard compact subgroup, and put \(z=s_j-s_{j+1}\) for two
adjacent blocks of sizes \(a\) and \(b\). The merged block embedding
\(\iota\) gives the restriction \(x\mapsto\phi(\iota(x)k)\) on
\(\mathrm{GL}_{a+b}(\mathbb A_F)\). The determinant norm power from
`adjacentSwapRestrictionExponent` makes this a normalized two-block section.
`adjacentSwapBlockSectionKernel` is the twisted open-cell kernel of that
section at the identity, with parameter \(z\) and matrix variable
\(Y\in\operatorname{Mat}_{b,a}(\mathbb A_F)\).

`adjacentSwapBlockSectionKernel_eq` identifies this kernel with the kernel
formed from the untwisted restriction. In the matrix formula the section is
evaluated at \(w^{-1}u(Y)\). The Weyl matrix and the unipotent matrix each
have determinant norm one, so the extra determinant twist is one there.

`intertwiningIntegral_adjacentSwap_eq_partialBlockSwapScalar_mul_of_isBlockSection`
assumes the compactness of the additive adele quotient, the unipotent
subgroup data for the adjacent-swap integral, and sphericity of the section
outside a finite set \(S\) of finite places. It uses presentations \(D,D'\)
of the first block and the contragredient of the second, together with a
presentation of the second block itself. The set \(S\) contains all three
exceptional sets. There is a right half-plane in \(z\) on which, whenever
the kernel is integrable for the rectangle measure, the adjacent-swap
integral at \(k\) equals
\[
\operatorname{partialBlockSwapScalar}(D,D';z)
\int_{\{Y:\,Y_v\text{ is integral for }v\notin S\}}
       \operatorname{adjacentSwapBlockSectionKernel}(\phi,k,z)(Y)\,dY.
\]
The scalar is the quotient of the partial pair Euler products at \(z\) and
\(z+1\).

The proof uses the smooth finite-level slices of a block section for
continuity and its radical invariance for the adjacent-swap reduction
`intertwiningIntegral_adjacentSwap_eq_blockSwapStandardIntegral`. This gives
the standard integral of the untwisted restriction at the identity. The
matrix integral formula and the equality of kernels replace it with the
standard integral of the normalized restriction.
`GeneralLinearAdjacentSwapSectionSlice` supplies the two-block section and
sphericity predicates. The double contragredient identity transports the
presentation of the second block to the presentation used by
`blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul`, which gives the
displayed factorization.
