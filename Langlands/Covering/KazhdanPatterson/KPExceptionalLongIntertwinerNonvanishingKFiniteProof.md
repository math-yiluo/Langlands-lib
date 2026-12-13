# Nonvanishing of the exceptional long intertwiner on compact-finite sections

`kpExceptionalLongIntertwinerNonvanishingKFinite` proves `KPExceptionalLongIntertwinerNonvanishingKFiniteStatement`. It uses the completed normalization of the exceptional residue in Kazhdan and Patterson, *Metaplectic forms*, §II.1, p. 114, with the Library convention for completed functions. The continued integral, its chamber identity and its residue are tested only on sections finite under the full preimage of the standard compact subgroup at infinity.

## Finding the section

Choose the holomorphic normalized family $N$ from `kpNormalizedIntertwiningExistence`. For reversal $w_0$, the smooth witness lemmas in `KPExceptionalLongIntertwinerKFiniteSmooth` give a smooth section with nonzero normalized value at zero. They use the star tensor comparison in ranks at least two and the identity operator in the remaining ranks. The exceptional exponent gaps imply strict decrease of $l$, so zero lies in the positive chamber $\Omega$ and hence in the strip of holomorphy.

By `IsKPNormalizedIntertwiningFamily.exists_compactFinite_ne_zero` there is an archimedean compact-finite section $f$ for which $N(w_0)f$ is nonzero. Fix a point $g$ where it is nonzero. All uses of the given continuation $I_w$ below are on this $f$.

## Comparing the continuations

Write $z_{ij}=n(\nu_i-\nu_j)$ and $P_a(\nu)=\prod_{i<j}\Lambda_{ij}(a+z_{ij})$. Let $T_f(\nu)$ be the normalized value on the flat family through $f$ with the target height removed. `LongKFinite.comparison` provides an entire factor $q$ with $q(0)\ne0$. Cancelling the Iwasawa height in the given chamber identity yields, on a nonempty open subset of the convergence chamber,

$$P_1(\nu) I_w(\nu)f(g)=P_0(\nu) E(\nu),\qquad E(\nu)=q(\nu)T_f(\nu)(g).$$

Here $E$ is holomorphic on $\Omega$ by holomorphy of the untwisted normalized value. Its value at zero is nonzero since the height there is one. The theorem `NormalizedCoefficient.eq_of_eq_on_open` extends the identity across $\Omega$ wherever the given meromorphic coefficient and both sets of completed factors are regular. Its density hypothesis follows from the inversion roots of reversal, which are all the positive roots.

## Taking the residue

The limit argument follows `KPExceptionalLongIntertwinerNonvanishingReduction`. Intersect the residue domain with the set where all shifted factors are analytic. This still gives a nontrivial neighborhood filter at zero by openness and density. The shifted product tends to a positive real number $a$ by `kpWeil_tendsto_normalizingProduct`. The analytic reciprocal germs of the unshifted completed factors ensure that $P_0$ is nonzero near zero on this domain. Hence there

$$P_0^{-1} I_w(\nu)f(g)=P_1^{-1} E(\nu)\longrightarrow a^{-1}E(0)\ne0.$$

Uniqueness of the limit identifies this value with the given residue evaluated at $f,g$. Thus the residue is nonzero on the compact-finite section space.
