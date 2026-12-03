# Compact coefficients of quasicuspidal representations on a whole cover

`kpDeterminantOrder` composes the cover projection, determinant and normalized
order, with codomain the multiplicative copy of \(\mathbb Z\). Its kernel
is the full preimage of the determinant-unit subgroup.

`hasCompactSmoothDualCoefficients_kpDeterminantOrder_ker` applies the covered
Levi form of Harish-Chandra's compactness theorem to the full group in positive
rank. The shape for the full simple-root set has a single block. A missing root
makes the corresponding upper parabolic proper, as witnessed by the lower
transvection across its cut. Quasicuspidality and transport along inclusion of
the lifted radical therefore give vanishing of the normalized Jacquet modules
required by `kpLeviHarishChandraForward`. The determinant-unit subgroup for the
single block identifies with the kernel of `kpDeterminantOrder` by a continuous
group equivalence. Transport along this equivalence gives compact support of
the smooth-dual coefficients on the kernel.

This specializes the compactness direction of Bernstein–Zelevinsky 1976,
Theorem 3.21, to the full group in the setting of Kaplan–Szpruch 2023, §3,
p. 4368. [Covered Levi proof](CoverHarishChandraForwardProof.md)
