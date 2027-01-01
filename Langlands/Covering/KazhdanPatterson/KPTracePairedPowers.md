# Comparison of radial convolution scales on the infinite block

Let $K$ be totally complex, put $D=\operatorname{kpCenterDegree}(r+1,n,c)$,
and let $q$ denote `kpBlockInfinite` from the product of the archimedean
covers to the infinite adelic linear group. Write $m$ for `leftHaarMeasure`
on the latter group. Fix the complex matrix Haar measure and the radii used
in the ordinary and covering radial families.

`PairedPowersStatement` gives a Haar measure $\gamma$ on the product of
covers and scales $x,y$ for `archLinearPower` with measure $m$ and
`radialCoverFamily` with measure $\gamma$, respectively. The covering family
uses the multiplier $1/D$ at every place and satisfies `CoverPowers`. For
every measurable set $U$ the real volumes, viewed in the complex numbers,
satisfy

$$m_{\rm real}(U)y = \gamma_{\rm real}(q^{-1}U)
  \left(\prod_{v\mid\infty} n^{r+1}/D\right)x.$$

This is an internal application of `pairedLocal` and `pairedTensor`.
`archBlockProjection_eq` identifies $q$ with `kpArchBlockProjection` by
computing each matrix coordinate, so `kpArchBlockProjection_spec` gives
properness and surjectivity. The ordinary product pulls back to the tensor
of the ordinary local pullbacks, by reindexing the archimedean subset by
infinite places. Choose local Haar measures and use `pairedLocal` with
$d=1/D$ to get both local scales. Take their product measures on the
covering side. `pairedTensor` gives the volume relation and both scaled
power families. The product of the local symmetries `coverPower_symmetry`
gives the required smoothing at index one. Reindex the product of the
ratios and cast the volume relation to the complex numbers.
