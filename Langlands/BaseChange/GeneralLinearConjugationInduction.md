# Conjugation integrals of `Ξ` on rational maximal tori of `GL_n(F)`

Let \(F\) be a nonarchimedean local field, \(\sigma\) the logarithmic matrix height
`matrixHeight` and \(|D(t)|\) the residue-normalized absolute value of the Weyl
discriminant `weylDiscriminant`. The integrals are lower Lebesgue integrals in
\([0,\infty]\), with the real-valued integrands embedded by `ENNReal.ofReal`.

## Definitions

- `glXi F k`: Harish-Chandra's function \(\Xi\) of \(\mathrm{GL}_k(F)\) in matrix
  coordinates, `rationalXi` for the standard integral points and the upper Borel
  subgroup, transported by `rationalPointsContinuousMulEquiv k F`. The compactness
  and Iwasawa hypotheses are `isCompact_glIntegralPoints` (from
  `generalLinearPacketCompact`) and `isIwasawaPair_glIntegralPoints` (from
  `generalLinearIntegralCompact`). `rationalXi_symm_eq_glXi` records that
  `rationalXi hK hI (e.symm g)` equals `glXi F k g` for any such hypotheses.
- `glMeasurableSpace`: the Borel σ-algebra on \(\mathrm{GL}_k(F)\), used as a local
  instance. `glHaar F k`: the Haar measure with \(\mathrm{GL}_k(\mathcal O)\) of
  volume one (`glHaar_integralGL`).
- `glConjIntegral F k d t`: the conjugation integral
  \(J_d(t) = \int \Xi(y^{-1}ty)\,(1+\sigma(y))^{-d}\,d\,\mathrm{glHaar}(y)\).
- `GLConjugationBound F n`: for every rational maximal torus \(T\) of
  \(\mathrm{GL}_n(F)\) there are \(d, C, e \ge 0\) with
  \(J_d(t) \le C(1+\sigma(t))^e/\sqrt{|D(t)|}\) for every regular semisimple
  \(t \in T\).
- `GLTwoBlockConstantTerm F`: for every \(0 < k < n\), let \(B\) be the two-block
  shape with sizes \(k\) and \(n-k\) (`twoBlock n k`). There are \(d', c \ge 0\) with
  \[
  \delta(x)^{1/2}\int_U \Xi_n(\mathrm{lev}(x)v)\,(1+\sigma(\mathrm{lev}(x)v))^{-d'}\,dv
  \le c\,\Xi_k(x_0)\,\Xi_{n-k}(x_1)
  \]
  for every \(x = (x_0, x_1)\) in the Levi, with \(\delta\) the modulus
  `LocalFieldData.leviModulus` and \(dv\) the Haar measure
  `orbitalDescentRadicalHaar` on the unipotent radical. This is Harish-Chandra's
  constant-term estimate for \(\Xi\) (Waldspurger, *La formule de Plancherel pour les
  groupes p-adiques*, 2003, Proposition II.4.5) on these Levi subgroups in matrix
  coordinates, with \(\Xi^M = \Xi_k \otimes \Xi_{n-k}\). This file does not prove it.

## Statements

- Properties of \(\Xi\): `glXi_nonneg`, `continuous_glXi`, `glXi_mul_mul`
  (bi-invariance under \(\mathrm{GL}_k(\mathcal O)\)), `glXi_inv`, `glXi_one`,
  `glXi_conj_integralGL`, and `glXi_scalar_mul`: \(\Xi(zg) = \Xi(g)\) for central
  scalars \(z\). `mem_integralRange_of_mem_integralGL` compares two descriptions of
  \(\mathrm{GL}_k(\mathcal O)\).
- `glConjIntegral_conj_le`: \(J_d(gtg^{-1}) \le (1+\sigma(g))^d J_d(t)\) for \(d \ge 0\).
  `glConjIntegral_anti`: \(J_d\) decreases in \(d\).
  `weylDiscriminant_scalar_mul`, `glConjIntegral_scalar_mul`: central scalars change
  neither \(D\) nor \(J_d\).
- `exists_glConjIntegral_le_of_regularElliptic`: if \(T\) is the centralizer of a
  regular elliptic element, there are \(d, C \ge 0\) with \(J_d(t) \le C/\sqrt{|D(t)|}\)
  for every \(t \in T\) with \(D(t) \ne 0\).
- `lintegral_twoBlock_le`: for \(d \ge 0\), on the Levi
  \(\mathrm{GL}_k \times \mathrm{GL}_{n-k}\) with the
  product of the measures `glHaar`,
  \(\int (1+\sigma(m))^{-d}\,\Xi_k(m_0^{-1}t_0m_0)\Xi_{n-k}(m_1^{-1}t_1m_1)\,dm
  \le J_{d/2}(t_0)\,J_{d/2}(t_1)\). `pi_glHaar_integral`: the product measure gives the
  integral points of a Levi volume one.
- `glConjIntegral_twoBlock_le`: given \(d \ge 0\) and the constant-term estimate on a
  two-block Levi with \(d', c \ge 0\), for \(t\) in the Levi with
  \(D_{\mathrm{rel}}(t) \ne 0\),
  \[
  J_{d+d'}(\mathrm{lev}(t)) \le 2^{d'}(1+\sigma(\mathrm{lev}(t)))^{d'}\,c\,
  |D_{\mathrm{rel}}(t)|^{-1/2}\,J_{d/2}(t_0)\,J_{d/2}(t_1) .
  \]
- `exists_twoBlock_of_not_regularElliptic`: if \(T\) is the centralizer of a regular
  semisimple \(\gamma\) that is not elliptic, there are a two-block shape, \(g\), and
  rational maximal tori \(T_0, T_1\) of the blocks such that every regular \(t \in T\)
  is \(g\,\mathrm{lev}(t_0, t_1)\,g^{-1}\) with \(t_i \in T_i\) regular semisimple and
  \(\mathrm{lev}(t_0, t_1)\) regular semisimple.
- `glConjugationBound`: `GLTwoBlockConstantTerm F` implies `GLConjugationBound F n`
  for every \(n > 0\).

## The implemented proof

**Central invariance.** The functional equation
(`setLIntegral_generalLinearRationalXi_mul_mul`) with a central \(z\) gives
\(\Xi(zy) = \Xi(z)\Xi(y)\), because \(\Xi(zky) = \Xi(k\,zy) = \Xi(zy)\) for
\(k \in \mathrm{GL}_k(\mathcal O)\). With \(y = z^{-1}\),
\(1 = \Xi(1) = \Xi(z)\Xi(z^{-1}) = \Xi(z)^2\), so \(\Xi(z) = 1\).

**Conjugation.** Substitute \(y = gz\) (left invariance). Then
\(1 + \sigma(z) \le (1+\sigma(g))(1+\sigma(gz))\), and `one_add_rpow_neg_le_of_le_mul`
gives the factor \((1+\sigma(g))^d\).

**Elliptic tori.** `exists_isCompact_scalar_mul_glCentralizer` writes every
\(t \in T\) as a central scalar times an element of a fixed compact set \(S\) of \(T\).
Central scalars change neither \(J_d\) nor \(D\), and
`WeylTorus.exists_conjugation_lintegral_le` bounds \(J_d\) on \(S\) for \(\xi = \Xi\), with
\(d\) from `exists_lintegral_generalLinearRationalXi_sq_lt_top`.

**Fubini on the Levi.** Since \(\sigma(m_i) \le \sigma(\mathrm{lev}(m))\)
(`matrixHeight_le_leviEmbedding`), \((1+\sigma(\mathrm{lev}(m)))^{-d} \le
(1+\sigma(m_0))^{-d/2}(1+\sigma(m_1))^{-d/2}\). The product measure on the two blocks
corresponds to the product of the two measures (`measurePreserving_piFinTwo`), and
`lintegral_prod_mul` splits the integral of a product.

**Two-block bound.** `lintegral_conj_leviEmbedding_le` with \(\xi = \Xi_n\),
\(\Phi(x) = \Xi_k(x_0)\Xi_{n-k}(x_1)\), the measures `glHaar` and their product,
followed by the Fubini bound.

**Torus structure.** `exists_twoBlock_of_regularSemisimple_of_not_regularElliptic`
gives \(g\) and \(m\) with \(g^{-1}\gamma g = \mathrm{lev}(m)\), regular semisimple blocks
with coprime characteristic polynomials. For regular \(t \in T\), \(g^{-1}tg\) commutes
with \(\mathrm{lev}(m)\), so it lies in the Levi (`glCentralizer_le_leviSubgroup`):
\(g^{-1}tg = \mathrm{lev}(t_M)\), with \(t_{M,i}\) in the centralizer of \(m_i\)
(`leviEmbedding_mem_glCentralizer_iff`). Regularity passes to conjugates
(`isRegularSemisimple_conj_iff`). It passes to the blocks because the
characteristic polynomial of \(\mathrm{lev}(t_M)\) is the product of those of the
blocks (`charpoly_leviEmbedding`), and a factor of a separable polynomial is
separable.

**Induction.** Strong induction on \(n\). If \(T\) is the centralizer of a regular
elliptic element, use the elliptic case with \(e = 0\). Otherwise take the two-block
structure, the bounds \((d_i, C_i, e_i)\) for \(T_0\), \(T_1\) (blocks of size \(< n\)), and
\((d', c)\) from the constant-term estimate. Put \(d = 2\max(d_0, d_1)\) and
\(D = d + d'\). For regular \(t = g\,\mathrm{lev}(t_M)\,g^{-1}\):

1. \(J_D(t) \le (1+\sigma(g))^D J_D(\mathrm{lev}(t_M))\) (conjugation);
2. the two-block bound, and \(J_{d/2}(t_{M,i}) \le J_{d_i}(t_{M,i}) \le
   C_i(1+\sigma(t_{M,i}))^{e_i}/\sqrt{|D(t_{M,i})|}\);
3. \(D_{\mathrm{rel}}(t_M) \ne 0\) (`relativeParabolicDiscriminant_ne_zero`), and
   \(D(t) = D(\mathrm{lev}(t_M)) = D(t_{M,0})\,D(t_{M,1})\,D_{\mathrm{rel}}(t_M)\)
   (`weylDiscriminant_conj`, `weylDiscriminant_leviEmbedding`), so the three square
   roots combine to \(\sqrt{|D(t)|}\);
4. \(\sigma(t_{M,i}) \le \sigma(\mathrm{lev}(t_M)) \le 2\sigma(g) + \sigma(t)\), so each
   \(1+\sigma(\cdot)\) is at most \((1+2\sigma(g))(1+\sigma(t))\).

This gives \(J_D(t) \le C(1+\sigma(t))^{d'+e_0+e_1}/\sqrt{|D(t)|}\) with \(C\) depending
only on \(T\) (through \(g\)). The final rearrangement of constants is the private
lemma `induction_step_aux`.
