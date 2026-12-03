# Local constituent comparison under isobaric weak base change

`Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalConstituentsStatement`
is the single-step local comparison for two isobaric weak base changes. Let
\(E/F\) be a cyclic extension of number fields with compact adele quotients.
Let \(C,D\) be weak base changes of \(A,B\), respectively. All four isobaric
data are unitary. Let \(v\) be a finite place of \(F\) with a single place
\(w\) above it in \(E\). Each constituent has a supercuspidal component at
\(v\) below and at \(w\) above. If the multisets of local constituent classes
of \(A,B\) at \(v\) agree, then those of \(C,D\) agree at \(w\).
`IsobaricData.localConstituentsAt` records ranks and multiplicities as well
as smooth isomorphism classes. This module states the comparison.

## Derivation by pair factors

For any two of the supplied transfers \(X\mapsto X'\) and \(Y\mapsto Y'\),
compare the pairs of constituents of \(X\) with the contragredients of the
constituents of \(Y\), and likewise above. At almost all finite places the
Euler factors match after multiplying over the powers of a norm-kernel
character \(\kappa\) below and over the places above. Inverting the second
set of Satake parameters for the contragredient commutes with the
residue-degree power. The equality for dual Euler factors uses the inverse
twist. The comparison with two auxiliary determinant twists localizes the
equality of gamma orders to \(v\). Uniqueness of \(w\) makes the upper sum
the sum of orders at that place. The powers of \(\kappa\) can be included
in the lower automorphic realizations, so the auxiliary twists may have
trivial infinite components.

For a unitary supercuspidal pair the order at zero of the gamma factor
against the contragredient is the indicator that the original two classes
are isomorphic. Thus the sum above is
\(\sum_\rho m_{X'}(\rho)m_{Y'}(\rho)\), where \(m_{X'}\) is the local
multiplicity function. The sum below counts isomorphic pairs after the
lower twists and depends only on the two lower local multisets. Apply this
to \((A,A),(A,B),(B,B)\). Equality of the lower multisets makes the
three lower counts equal. Taking the first plus the third minus twice the
second on the upper side gives
\(\sum_\rho (m_C(\rho)-m_D(\rho))^2=0\). Each multiplicity agrees, proving
the multiset equality. Both sums can be taken over the union of the finite
supports.

Arthur–Clozel, Chapter III, Definition 1.1 and §§2–3, printed pp. 199–201,
give the spherical power rule, tensor-product denominators, and the
root-of-unity product. Henniart–Herb, §8.16, printed pp. 180–183, use the
comparison of completed pair equations with auxiliary twists for
automorphic induction. The present derivation uses the Euler matching for
two given weak base changes and takes the orders at zero in the
functional-equation comparison. It uses
`Langlands.RankinSelberg.unitarySupercuspidalPairGammaOrder`, derived from
Jacquet–Piatetski-Shapiro–Shalika, Proposition (8.1), printed p. 443, and
Getz–Hahn, Theorem 11.5.2, printed p. 305. Applying the three comparisons
to the difference of the multisets gives the single-step conclusion.

## Retained sources

| Source ID | SHA-256 | Printed pages |
|---|---|---|
| `arthur-clozel-1989-base-change` | `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19` | 199–202 |
| `henniart-herb-1995-induction` | `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` | 180–183 |
| `jpss-1983-rankin-selberg` | `d9feed6388ca5acf02ecc6a8cce984871a7c28f062ff441e45a71fa2d8962245` | 443 |
| `getz-hahn-2024-automorphic-representations` | `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507` | 305 |
