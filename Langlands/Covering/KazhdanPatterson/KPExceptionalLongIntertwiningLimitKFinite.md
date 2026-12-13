# The normalized long limit on compact-finite sections

`kpExceptionalLongIntertwiningLimitKFinite` proves the implication
`KPExceptionalLongIntertwiningLimitKFinite`. It adapts the argument of
`KPExceptionalLongIntertwiningLimit` to the domain of
`KPExceptionalGlobalKernelKFiniteProperties`. Throughout, \(S\) consists of the members of
`kpEisensteinSections` satisfying `IsInfiniteSubgroupFinite` for `kpCoverProjection D`
and `kpArchimedeanCompact K r`.

## Statement

Fix the restricted product cover, its rational splitting, a central character \(\varepsilon\)
on the coefficient group and a covolume-one additive Haar measure as in the global
comparison. Suppose `KPNormalizedIntertwiningHolomorphyKFiniteProperties` holds.
Take an exceptional Eisenstein character \(\omega\) with exponent \(l\), root characters
\(\chi_{ij}\) and completed L-functions \(\Lambda_{ij}\). Suppose `Iw` is meromorphic
on the common regular domain \(U\) in the sense of `IsMeromorphicOn` and agrees in the
dominant chamber with the long intertwining integral after removal of the height
character. Both conditions are imposed only for \(f\in S\).

There is an operator `Ĩ` satisfying `IsKPExceptionalResidue D S Λ Iw U Ĩ`. Its values for
\(f\in S\) and any cover element \(g\) are
\[
 \widetilde I f(g)=\lim_{\nu\to0}
 \left(\prod_{i<j}\Lambda_{ij}(z_{ij})\right)^{-1} I_w(\nu,f,g),
 \qquad z_{ij}=n(\nu_i-\nu_j).
\]
The limit runs through \(\nu\in U\) with every \(\Lambda_{ij}\) analytic at \(z_{ij}\).
We use Tate's normalization. As explained in `KPExceptionalResidueStatement`, the
operator of Kazhdan and Patterson, *Metaplectic forms*, §II.1, p. 114, is
\(\pi^{-r_2r(r-1)/2}\) times this limit, with \(r_2\) the number of complex places.

## Proof

The operator is defined pointwise by `limUnder`. To prove convergence, fix \(f\in S\)
and \(g\). Exceptionality gives \(n(l_i-l_j)=j-i\) for \(i<j\), placing the origin of
the deformation in the closed chamber. Apply normalized intertwining holomorphy
there for `Fin.revPerm`. This permutation is its own inverse and inverts every
positive root. Thus on the common regular locus near zero a holomorphic \(h\) satisfies
\[
 \left(\prod_{i<j}\Lambda_{ij}(1+z_{ij})\right)I_w(\nu,f,g)
   =\left(\prod_{i<j}\Lambda_{ij}(z_{ij})\right)h(\nu).
\]

`exists_tendsto_inv_prod_mul_of_eq_mul` passes from this identity to convergence on
the full residue domain. It uses continuity of `Iw` on \(U\), meromorphy and local
nontriviality of the completed functions, and analytic representatives of their
reciprocals at zero and one. At zero these come from
`IsKPAdelicExceptionalCharacter.exists_analyticAt_inv_completedLFunction`. At one,
\(|\chi_{ij}|=\|\cdot\|^{j-i}\) puts the argument in the region of absolute convergence,
so `HeckeCharacter.IsCompletedLFunction.exists_analyticAt_inv_eq` applies.
