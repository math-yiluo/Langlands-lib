# Sections induced from cuspidal data of several blocks

Let \(P=MU\) be the standard upper block parabolic of \(\mathrm{GL}_{n+1}\)
with block sizes \(m_i+1\), and let \(T_i\) be actual cuspidal operator
realizations of the corresponding general linear groups. The two predicates in
`Langlands.Global.GeneralLinearBlockSection` use the compact picture for
normalized parabolic induction. They extend
`CuspidalPairEisenstein.IsSection` and
`CuspidalPairEisenstein.IsSphericalSectionOutside` by taking the product over
the blocks of `CuspidalBlockInduction.blockShape`. In the two-block
convention of the pair predicates the second realization is chosen as
`dualRealization T'`. [Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*, II.1.1–II.1.2](https://doi.org/10.1017/CBO9780511470905.007)

`IsBlockSection hm T φ` requires smoothness in the archimedean variable,
invariance on the right by a single open subgroup of the finite adelic group,
and a finite-dimensional span of the right translates by the standard maximal
compact subgroup \(K\). The function is invariant under left translation by
\(U(\mathbb A_F)\). For each \(\kappa \in K\), its normalized Levi slice
\[
z\longmapsto \delta_P(z)^{-1/2}\phi(z\kappa)
\]
belongs to the complex span of the functions
\(z\mapsto \prod_i x_i(z_i)\), with \(x_i\) any realized cusp form of
\(T_i\). Here `leviHalfCharacter` supplies \(\delta_P^{1/2}\), and
`ContinuousRationalFunctions.evaluate` evaluates the realized forms on
adelic points of the individual blocks.

`IsBlockSphericalSectionOutside hm T S φ` requires right invariance by the
locally embedded \(\mathrm{GL}_{n+1}(\mathcal O_v)\) for every finite
\(v\notin S\). It also requires that each normalized Levi slice belong to
the same type of span with each \(x_i\) fixed by its block's integral
subgroup at every \(v\notin S\). The smooth section and spherical
conditions are expressed by two predicates so that they can be used
together as hypotheses.
