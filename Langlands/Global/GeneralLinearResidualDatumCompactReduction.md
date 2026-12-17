# Evaluation of permutation operators at compact points

For a block shape $B$, let $P$ denote the corresponding parabolic and $M$ its Levi subgroup. The function `datumLeviTranslate F B m v` is $g\mapsto v(mg)$, with $m$ embedded by the standard Levi inclusion. For $v$ in `datumAutomorphicSpace F B`, `datumLeviTranslate_regular` proves continuity and invariance under the adelic unipotent radical using normalization of that radical by $M$.

For a permutation $w$ write $Q$ for the target parabolic. `exists_datumPermutationOperator_compact` shows that for each adelic point $p$ and automorphic input $v$ one can choose a source Levi point $m$, a standard compact point $k$ and a nonzero scalar $c$ such that for every parameter $s$,

$$
 M_B(w,s)v(p)=c\, M_B(w,s)(g\mapsto v(mg))(k).
$$

The proof uses `ParabolicSliceAutomorphy.exists_radical_levi_compact` to factor $p=u x k$ for $Q$. Target invariance removes $u$. `IsIwasawaCompact.intertwiningOperator_levi_mul`, with `intertwiningStabilizerModulus`, gives the formula with $m$ the conjugate of $x$ in the source Levi and $c=\delta_Q(x)^{1/2}\delta_P(m)^{-1/2}$. The target height factor is exactly the untwisting factor of the compact-point operator. This identity for the defined integrals makes no assertion about their absolute convergence outside a convergence region.

`HasPairClearing.const_mul` scales the analytic extension and its strip bounds by a constant and its norm, respectively. Thus `HasAdjacentValue.of_compact` reduces the required one-variable property to the compact evaluations for all source Levi translates. These are internal specializations of the parabolic translation and invariance formulas.
