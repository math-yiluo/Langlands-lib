# The normalized constant term of the spherical unit

Let \(E\) be a nonarchimedean local field with ring of integers
\(\mathcal O_E\), \(G = \mathrm{GL}_n(E)\), \(K = \mathrm{GL}_n(\mathcal O_E)\)
(`standardMaximalCompact E n`), and \(P = MU\) the standard block upper
triangular parabolic of a block shape \(B\) with blocks
\(n_1, \dots, n_r\). This module proves that the normalized constant term
`normalizedParabolicConstantTerm E B` of the characteristic function
\(\mathbf 1_K\) is the characteristic function \(\mathbf 1_{K_M}\) of
\(K_M = \prod_i \mathrm{GL}_{n_i}(\mathcal O_E)\) (`leviIntegralCompacts E B`).

This is the elementary fact that the constant term sends the unit of the
spherical Hecke algebra of \(G\) to the unit of that of \(M\). It is the input for unit tests at unramified places in the descent of
Henniart–Herb, *Automorphic Induction for GL(n) (over Local Nonarchimedean
Fields)*, §7.8, where the unit of \(\mathrm{GL}_{m(p+1)}(E')\) descends to the
unit of its Levi \(\mathrm{GL}_m(E')^{p+1}\).

## Conventions

The module `Langlands.BaseChange.NormalizedParabolicConstantTerm` defines
`normalizedParabolicConstantTerm E B φ` and evaluates it in
`normalizedParabolicConstantTerm_apply`:
\[
  \varphi_P(m) = \delta_P(m)^{1/2} \int_U \int_K
    \varphi(k^{-1} m u k)\, dk\, du,
\]
with the probability Haar measure on \(K\) and the Haar measure on \(U\)
(`standardRadicalHaar E B`) that gives \(U \cap K\) volume one
(`standardRadicalHaar_radicalCompact`). The half modulus is
`(LocalFieldData.ofInstances E).leviHalfModulus B`.

## Results

- `leviEmbedding_mul_radical_mem_standardMaximalCompact_iff`: for
  \(m \in M\) and \(u \in U\), \(mu \in K\) if and only if \(m \in K_M\)
  and \(u \in K\). This specializes `leviEmbedding_mul_mem_integralGL_iff`
  to the elements of the unipotent radical.
- `leviHalfModulus_eq_one_of_mem_leviIntegralCompacts`: the half modulus is
  \(1\) on \(K_M\). Every block of an element of \(K_M\) lies in a compact
  subgroup, so its determinant has norm one; hence the element lies in the
  norm-one subgroup of the Levi, which is in the kernel of the modulus.
- `normalizedParabolicConstantTerm_unit`: if \(\varphi = \mathbf 1_K\), then
  \(\varphi_P = \mathbf 1_{K_M}\). The proof: \(K\) is a group, so
  \(\mathbf 1_K(k^{-1} m u k) = \mathbf 1_K(mu)\) for \(k \in K\), and the
  integral over \(K\) is \(\mathbf 1_K(mu)\) because \(K\) has measure one.
  If \(m \in K_M\), then \(\delta_P(m)^{1/2} = 1\), and by the first result
  the integrand over \(U\) is the indicator of \(U \cap K\), whose measure is
  one. If \(m \notin K_M\), the first result shows the integrand vanishes.

## Statement

`NormalizedParabolicConstantTermUnitStatement` states the last result for
every nonarchimedean local field \(E\) in universe `u`, every block shape
\(B\) of \(n\), every Borel measurable structure on \(K\) and on the unipotent
radical, and every Schwartz–Bruhat function \(\varphi\) on
\(\mathrm{GL}_n(E)\) whose underlying function is \(\mathbf 1_K\):
the underlying function of `normalizedParabolicConstantTerm E B φ` is the
indicator of `leviIntegralCompacts E B`. The theorem
`normalizedParabolicConstantTermUnit` proves it by
`normalizedParabolicConstantTerm_unit`.
