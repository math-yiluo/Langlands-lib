# Logarithmic block heights at the infinite places

For a number field `K` and a block shape `B`, `kpInfiniteBlockHeight` maps the standard parabolic of the infinite adelic general linear group to the Euclidean space indexed by the blocks, written multiplicatively. Its coordinate at block `i` is the real logarithm of `infiniteBlockDeterminantNorm` on the Levi projection. These are the normalized determinant norms, with exponent one at real places and two at complex places. All block coordinates are retained here, including the direction of the total determinant.

For a block of positive size `d`, `kpInfiniteBlockScalar` takes the same positive real scalar

\[
\exp\bigl(t/(d[K:\mathbb Q])\bigr)
\]

at every infinite place. Its determinant raises the scalar to the power `d`, and taking the archimedean norm contributes the degree since the place multiplicities sum to `[K:ℚ]`. Thus `kpInfiniteBlockScalar_log` recovers `t`. Applying this construction to every block gives the homomorphic section `kpInfiniteBlockSection`, with `kpInfiniteBlockHeight_section` following from the Levi projection identity.

The entrywise proof of `smooth_kpInfiniteBlockSection` uses the continuous additive real embedding into mixed coordinates as a real linear map. Each diagonal entry is its composition with an exponential of a scaled coordinate, and the other entries are zero. Matrix assembly is continuous linear. The units embedding then gives continuity into the parabolic.

`kpInfiniteBlockFactorization` combines the splitting with `PrimitiveAdelicHeight.exists_infinite_iwasawa`. The upper triangular factor belongs to the indicated parabolic and the compact factor to `standardInfiniteCompact`. The resulting `SplitCompactFactorization` gives access to the compact induction Haar formula with the actual kernel of the block height.
