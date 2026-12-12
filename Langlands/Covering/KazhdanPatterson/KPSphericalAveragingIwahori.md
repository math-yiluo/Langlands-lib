# Iwahori invariance of the unipotent average

The proof of Iwahori invariance factors an element of the upper Iwahori
subgroup as an integral lower triangular element times an integral upper
unipotent element.
`exists_liftedLowerTriangular_mul_borelRadical_of_mem_liftedUpperIwahori`
lifts this factorization through the normalized integral splitting. For a
weakly dominant central element \(z\) of the covered torus, conjugation
\(l\mapsto z^{-1}lz\) sends the lifted integral lower triangular subgroup
into \(K^*\), the lift of the integral level. The proof splits \(l\) into an
opposite radical and a torus factor. For a lower off-diagonal entry, the
diagonal conjugation multiplies that entry by a ratio of absolute value at
most one. Uniqueness of the opposite radical section transfers this
calculation to the cover, and \(z\) commutes with the torus factor.

If \(v\) is \(K^*\)-fixed, the lifted lower triangular subgroup therefore
fixes \(\pi(z)v\). Factoring the inverse of an Iwahori element shows that its
action on \(\pi(z)v\) gives a translate by the lifted integral upper
unipotent subgroup. That subgroup lies in the Iwahori, so the two orbits
agree. `orbitMean_integralBorelRadical_mem_fixedVectors` identifies their
finite means in a smooth representation and proves that the mean is
Iwahori-fixed.

`integral_apply_eq_apply_orbitMean` connects the finite mean to integration.
For a representation with locally constant orbit maps on a compact
Hausdorff group, averaging a complex linear functional against Haar
probability measure gives a right-invariant linear functional. It has
constant value on each orbit and agrees with the original functional on
fixed vectors. Applying these facts to the mean of the finite orbit
identifies each of its scalar coefficients with the corresponding Haar
integral.

The finite orbit identity gives the invariance established by a
measure-preserving change of variables in D. A. Kazhdan and S. J.
Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), printed
pp. 88–89. Literature ID `kazhdan-patterson-1984-metaplectic-forms`,
SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
