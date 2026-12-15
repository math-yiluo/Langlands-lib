# Integral conjugation to the restriction embedding

Let $E/F$ be a finite extension of characteristic-zero nonarchimedean local fields with compatible valuations and let $d=[E:F]$. The statement `KPTameIntegralRestriction` gives an integral basis $b$ of $E/F$ and a conjugation formula. For any linear isomorphism $e:F^{md}\to E^m$ carrying one standard lattice onto the other, there is a single $k\in\mathrm{GL}_{md}(\mathcal O_F)$ such that

$$
k g k^{-1}=\operatorname{Res}_b(z)
$$

whenever $e(gv)=z e(v)$ for every vector $v$ and $z\in\mathrm{GL}_m(E)$. Here $\operatorname{Res}_b$ is `BaseChange.restrictionEmbedding`. The formula allows simultaneous passage from integral torsion coordinates to the matrix convention of cyclic induction.

The proof `kpTameIntegralRestriction` uses `LocalField.suppliedPadicExtension` and `PadicField.TopologicalData.exists_integralBasis` to choose the basis with the original integer rings. Expanding each component in $b$ gives the coordinates of `BaseChange.restrictionColumnBasis`. Composing this map with $e$ preserves the standard lattice in both directions, so evaluation on standard vectors proves integrality of the two change-of-basis matrices. The intertwining equation follows from `BaseChange.restrictionMatrixAlgHom_eq_toMatrix`.
