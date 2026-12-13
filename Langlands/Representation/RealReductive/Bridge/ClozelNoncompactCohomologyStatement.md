# Comparing the noncompact Euler–Poincaré characteristics

`Langlands.RealReductive.Bridge.ClozelNoncompactCohomologyStatement` takes the compact and Lie isomorphisms preserving the compact Lie subalgebras and adjoint actions for `n ≥ 1`. Given linear equivalences to the finite vectors of a `NoncompactRepresentation` and to its coefficient space intertwining both actions, it asserts a linear equivalence of the relative tensor cohomologies in each degree and equality of their Euler sums.

This internal comparison identifies the two degree conventions for the Euler–Poincaré characteristic in the trace formula of Clozel (1991), §3.4, printed p. 118, Corollary 3.11. The matrix convention stops at `2(n−1)` while `RealReductiveGroup.eulerPoincare` sums up to the dimension of the complexified Lie algebra.

Source `clozel-1991-selfdual-galois`, SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
