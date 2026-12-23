# Proof of the vanishing of the sums of translated unipotent terms

This module proves the four statements of
`Langlands.Stabilization.Geometric.UnipotentVanishing`. They are the
parabolic vanishings of p. 128 and the identities (9.3) and (9.4) of James
Arthur, *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), §9. The proof follows Arthur's and uses
Proposition 2.2 as proved in
`Langlands.Stabilization.Geometric.ParabolicReductionProof`.

## `endoscopicParabolicVanishing`

The two parabolic forms are equal term by term. For each \(M\) and
\(\gamma\), the coefficient hypothesis replaces \(a^{M,\mathcal E}(\gamma)\)
by \(a^M(\gamma)\). If \(\gamma\) lies in `basis.Γorb`, Local Theorem 1′(a)
replaces \(I^{\mathcal E}_M(\gamma,f)\) by \(I_M(\gamma,f)\). Otherwise
\(a^M(\gamma)=0\) and both terms are zero. No finiteness is needed.

## `stableParabolicVanishing`

Every summand \(b^{\widetilde M'}(\delta')S^G_M(M',\delta',f)\) is zero. If
`Pr M e` holds, the linear form vanishes on the unstable function \(f\).
Otherwise the linear form is zero. Hence every inner `finsum`, and every
finite sum over \(M\) and \(M'\), is zero.

## `endoscopicUnipotentVanishing`

Proposition 2.2(a) (`endoscopicParabolicReduction`) gives (2.4) at \(f\).
For each \(t\), the regrouping hypotheses write
\(I^{\mathcal E}_{t,\rm disc}(f)\) and \(I_{t,\rm disc}(f)\) as `finsum`s
over the same set of \(\nu\). By (9.1) these sums agree term by term
(`finsum_mem_congr`), so the difference is zero. The sum over \(t\) is then
`tsum_zero`. The left-hand side of (2.4) vanishes by
`endoscopicParabolicVanishing`. So (2.4) becomes \(0=0-\sum_z(\cdots)\),
which is (9.3) (`linear_combination`).

## `stableUnipotentVanishing`

Proposition 2.2(b) (`stableParabolicReduction`) gives (2.5) at \(f\). The
regrouping and (9.2) give \(S^G_{t,\rm disc}(f)=0\) for every \(t\). The
left-hand side of (2.5) vanishes by `stableParabolicVanishing`, which gives
(9.4).

`unipotentVanishing` is the conjunction of the four theorems.
