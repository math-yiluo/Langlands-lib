# Integrated tests on commuting actions at one level

`KPRapidLevelAction` collects the archimedean and finite actions on a common Hilbert space. The actions commute, the finite action is jointly continuous in the parameter, group element and vector, and the archimedean operators restricted to the level have rapid Hilbert–Schmidt decay. `exists_kpRapidLevelAction` produces these data from the hypotheses of the compact induction construction with joint continuity on the fibre. It retains the pointwise formula for the finite action and the normalized block orbits. `affine` restricts the family to any injectively parametrized affine subspace in finite dimension.

The operator `test` integrates against an integrable finite test and then applies a smooth compactly supported archimedean kernel. `test_fixed` uses left invariance of the finite test at an element to show that it fixes every output. Commutation with the archimedean action carries the equality through the second integral. For a local representation intertwined by the inclusion of a closed subspace, the action and its adjoint preserve that subspace. They therefore commute with orthogonal projection, giving `compression_fixed` on the diagonal block.

For orthogonal closed separable subspaces $W_i$, write $A_i(x)$ for the compressed test at parameter $x$. Suppose the finite test is left invariant by the level and the operators $B_i(x)$ on $W_i$ are weakly measurable with a common almost everywhere bound $b(1+\lVert x\rVert)^p$. Then `traceSummable` gives trace class almost everywhere, integrability of each trace, and

$$\sum_i\int |\operatorname{tr}(B_i(x)A_i(x))|\,d\mu(x)<\infty$$

for additive Haar measure on the finite dimensional real parameter space. Joint continuity gives the measurability conditions in `KPTraceSummable.of_finite_level`. Choosing a decay exponent greater than the dimension plus $p$ makes the resulting bound integrable.
