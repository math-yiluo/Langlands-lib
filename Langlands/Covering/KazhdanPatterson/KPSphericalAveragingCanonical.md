# The spherical average in the canonical tame model

`sphericalAveraging_canonical` computes the unipotent Haar average in
Theorem I.4.3 for the canonical tame model and the coordinate Haar measure
in the longest standard intertwining integral. Let \(v\) be a spherical
vector in the image of the integral and \(z\) a weakly dominant element of
the centre of the covered torus. The orbit mean \(w\) of \(\pi(z)v\) over
the lifted integral upper unipotent subgroup is Iwahori-fixed by
`orbitMean_integralBorelRadical_mem_fixedVectors`.

The inclusion of the intertwiner image sends \(w\) to an Iwahori-fixed
vector in the target principal series. Averaging a preimage over the
Iwahori preserves its image because the intertwining map commutes with the
averages. `longestIntertwiner_mem_fixedVectors`, the spherical image
property of Proposition I.4.4, then makes the image of \(w\) spherical.

Use the scalar model's evaluation at the identity as the linear functional
in `integral_apply_eq_apply_orbitMean`. Left invariance under the lifted
upper unipotent radical and covariance under the covered torus centre
give the constant integrand
\({}^{w_0}\omega(z)\delta_B^{1/2}(z) v(1)\).
Spherical vectors are determined by this evaluation. Indeed, the
Iwahori coordinates at permutation representatives determine the vector,
and those representatives belong to \(K^*\), so spherical fixedness
makes all these coordinates equal to the value at the identity.
Consequently \(w={}^{w_0}\omega(z)\delta_B^{1/2}(z)v\). Applying the
orbit-mean integral identity to any complex linear functional proves the
scalar integral formula.

The source is D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), Theorem I.4.3 on printed p. 87, its proof on
pp. 88–89, and Proposition I.4.4 on p. 88 with its proof on pp. 89–90.
Literature ID `kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
