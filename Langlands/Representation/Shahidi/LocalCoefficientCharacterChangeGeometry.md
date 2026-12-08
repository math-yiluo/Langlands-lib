# Diagonal conjugation in the two rectangular Jacquet integrals

Write `D_k(a) = diag(a^(k−1), …, a, 1)`. The restrictions of `D_(M+N)(a)`
to the ordered blocks of ranks `M, N` are `a^N D_M(a)` and `D_N(a)`.
The same decomposition in the order `N, M` uses `a^M D_N(a)` and `D_M(a)`.
`upperCoordinates` expresses conjugation on the upper rectangle by these
blocks as left and right matrix multiplication.

`sourceWeyl_radical` and `targetWeyl_radical` move the inverse of the full
diagonal across the corresponding unipotent element and block permutation.
They identify the resulting left factors in the original and swapped Levi
subgroups. The two kernel lemmas apply the standard-character conjugation
formula at every first-superdiagonal entry. Thus the kernel for `ψ(a ·)` at a
matrix equals the kernel for `ψ` at its conjugated coordinates.

The diagonal translation of Whittaker data comes from JPSS 1983, §2.1, printed
p. 385, `jpss-1983-rankin-selberg`, SHA-256
`d9feed6388ca5acf02ecc6a8cce984871a7c28f062ff441e45a71fa2d8962245`.
The block identities are the application to Shahidi's Jacquet coordinates of
the diagonal conjugation in [CharacterChange](../Whittaker/CharacterChange.md).
