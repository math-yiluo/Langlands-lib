# Spherical majorization of the sum over the rational torus of a Borel-induced function

In Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHES 59 (1984), §II.1–II.2, a function
\(f_0\) in the space induced from \(\tilde H_{n,\mathbb A} \tilde Z_{\mathbb A}\) is written as
\(f_0(g) = \sum_t f(\sigma(t) g)\), where \(f\) is induced from the larger subgroup
\(\tilde H_{*,\mathbb A}\) and \(t\) runs through the rational torus modulo
\(H^*_{n,k} Z^*_k\). Exchanging this sum with integrals requires a bound for the sum of the
absolute values. This module proves such a bound: the sum of \(\lVert f(\sigma(t)x)\rVert\) is at most
a finite constant times the spherical weight with exponents \(l + \rho\) at the projection of
\(x\), as soon as only finitely many classes \(t\) contribute over each compact set of ideles.

Notation: \(E\) is the cover `D.cocycle.Extension` of \(\mathrm{GL}_r(\mathbb A_K)\) with
projection \(p\) = `kpNumberFieldAdelicProjection D`; \(\sigma\) is a lift of
\(\mathrm{GL}_r(K)\) with \(p \circ \sigma\) the inclusion of rational points;
\(\mathrm{diag}(t)\) is the diagonal matrix of a tuple \(t\); \(T\) = `kpRationalPowerCenterTorus D c σ`
is the subgroup of \((K^\times)^r\) of tuples \(t\) with \(\sigma(\mathrm{diag}(t))\) in
\(\tilde H_{n,\mathbb A} \tilde Z_{\mathbb A}\) = `kpPowerCenterPreimage D c`; \(\rho\) = `borelRho r`.

## Results

- `diagonalMatrixUnits_conj_mem_upperUnipotent`: over a commutative ring, conjugation
  \(g \mapsto d g d^{-1}\) by an invertible diagonal matrix \(d\) maps upper unipotent matrices to
  upper unipotent matrices.

In the following, \(H_s\) is a subgroup of \(E\) with
\(\tilde H_{n,\mathbb A} \tilde Z_{\mathbb A} \le H_s \le\) `borelPreimage p`, \(\omega\) is a
character of \(\tilde H_{n,\mathbb A} \tilde Z_{\mathbb A}\) with real exponent \(l\)
(`IsKPEisensteinExponent D c ω l`), and \(\omega'\) is a character of \(H_s\) restricting to
\(\omega\).

- `norm_mul_of_mem_kpPowerCenterPreimage`: if \(f\) satisfies the left law
  \(f(me) = \omega'(m)\,\delta^{1/2}(m)\,f(e)\) for \(m \in H_s\) (the first part of
  `IsBorelInducedLaw`), and \(m \in \tilde H_{n,\mathbb A} \tilde Z_{\mathbb A}\) lies over
  \(\mathrm{diag}(t)\) with idele entries \(t_i\), then
  \(\lVert f(me)\rVert = \prod_i |t_i|^{l_i + \rho_i}\,\lVert f(e)\rVert\).
- `norm_eq_of_kpNumberFieldAdelicProjection_eq`: under the same hypotheses, \(\lVert f(x)\rVert\)
  depends only on \(p(x)\).
- `kpRationalTorusNormSum D c σ f x` (definition) is the sum in \([0,\infty]\)
  \[ \sum_{\tau \in (K^\times)^r / T} \lVert f(\sigma(\mathrm{diag}(t_\tau))\,x)\rVert, \]
  where \(t_\tau\) = `Quotient.out τ` is the chosen representative of \(\tau\).
- `exists_kpRationalTorusNormSum_le_iwasawaWeight`: let \(f\) lie in
  `borelInducedFunctions p U H_s hB ω'` for the unipotent lift family
  `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`. Suppose that for every compact set
  \(C\) of ideles the image in \((K^\times)^r/T\) of `kpContributingRationalTuples D σ f C` is
  finite; this set consists of the tuples \(t\) with \(f(\sigma(\mathrm{diag}(t))\,e) \ne 0\) for some
  \(e\) with \(p(e) = \mathrm{diag}(q)\,k\), \(q \in C^r\), \(k\) in the standard maximal compact
  subgroup. Then there is \(M < \infty\) with
  \[ \text{`kpRationalTorusNormSum D c σ f x`} \le M \cdot \text{`iwasawaWeight`}_{l+\rho}(p(x))
  \quad\text{for all } x \in E. \]

## Proofs

**Conjugation.** The \((a,b)\) entry of \(d g d^{-1}\) is \(d_a g_{ab} d_b^{-1}\); it vanishes below
the diagonal and equals \(1\) on it.

**Power-center law in norm.** The left law gives
\(\lVert f(me)\rVert = \lvert\omega'(m)\rvert\,\lvert\delta^{1/2}(m)\rvert\,\lVert f(e)\rVert\). Here
\(\omega'(m) = \omega(m)\) has absolute value \(\prod_i |t_i|^{l_i}\) by the exponent hypothesis, and the
modulus factor of the diagonal matrix has absolute value \(\prod_i |t_i|^{\rho_i}\)
(`norm_parabolicHalfCharacter_borelDiagonal`). If \(p(x) = p(y)\), then \(x y^{-1}\) is the image
of an element of the coefficient group \(A\) (`kpNumberFieldAdelicProjection_eq_one_iff`); such an
element lies in \(\tilde H_{n,\mathbb A} \tilde Z_{\mathbb A}\) (`inl_mem_kpPowerCenterPreimage`)
over the identity matrix, so the factor is \(1\).

**Majorant.** The proof follows `kpEisensteinSection_exists_norm_le_iwasawaWeight`.

1. Put \(N(g) = \lVert f(e)\rVert\) for any \(e\) with \(p(e) = g\); it is well defined by the previous
   result and continuous because \(p\) is a surjective local homeomorphism, hence a quotient map.
   The unipotent law makes the stabilizer \(\{u : f(u\,\cdot) = f\}\) a subgroup whose image under
   \(p\) contains all block unipotent matrices, hence all upper unipotent matrices
   (`upperUnipotent_mem_of_blockUnipotent`); so \(N(u g) = N(g)\) for upper unipotent \(u\).
   For \(m\) as in the power-center law, \(N(p(m) g) = \prod_i |t_i|^{l_i+\rho_i} N(g)\). For
   \(z \in T\), \(p(\sigma(\mathrm{diag}(z)))\) is the diagonal matrix of the principal ideles of
   \(z_i\), which have norm \(1\) by the product formula (`IdeleAbsoluteValue.full_diagonalUnits`);
   hence \(N(p(\sigma(\mathrm{diag}(z))) g) = N(g)\).
2. Put \(\Phi(g) = \sum_\tau N(p(\sigma(\mathrm{diag}(t_\tau))) g)\) in \([0, \infty]\), so that
   `kpRationalTorusNormSum D c σ f x` \(= \Phi(p(x))\). Since diagonal matrices normalize the upper
   unipotent matrices, \(\Phi(u g) = \Phi(g)\) for upper unipotent \(u\). For a rational tuple \(a\),
   \(\Phi(p(\sigma(\mathrm{diag}(a))) g) = \Phi(g)\): the representative of \(\tau \cdot [a]\) differs
   from \(t_\tau a\) by an element of \(T\), which does not change \(N\) by step 1, and
   \(\tau \mapsto \tau [a]\) is a bijection of the quotient. For \(m\) as in the power-center law,
   \(\Phi(p(m) g) = \prod_i |t_i|^{l_i+\rho_i}\,\Phi(g)\), since diagonal matrices commute
   (`ENNReal.tsum_mul_left`).
3. Let \(C\) be a compact set of ideles such that every idele is \(a s^n q\) with \(a \in K^\times\),
   \(q \in C\) and \(|s^n| = |x|\) (`exists_isCompact_idele_power_remainders`), and let
   \(G_0 = \mathrm{diag}(C^r)\,K_{\mathrm{std}}\), a compact set. For \(g \in G_0\), a class \(\tau\)
   gives a nonzero term only if it lies in the finite set
   \(T_0\) = image of `kpContributingRationalTuples D σ f C`. Each
   \(g \mapsto N(p(\sigma(\mathrm{diag}(t_\tau))) g)\) is continuous, hence bounded by some \(B_\tau\)
   on \(G_0\); so \(\Phi \le M := \sum_{\tau \in T_0} B_\tau\) on \(G_0\), and \(M < \infty\).
4. For \(x \in E\), write \(p(x) = b k\) in the standard Iwasawa decomposition with diagonal part
   \(t\) of \(b\), and write \(t_i = a_i s_i^n q_i\) as in step 3. Then
   \(p(x) = u \cdot p(\sigma(\mathrm{diag}(a))) \cdot p(m) \cdot \mathrm{diag}(q) k\) with \(u\) upper
   unipotent and \(m\) over \(\mathrm{diag}(s^n)\) in \(\tilde H_{n,\mathbb A} \tilde Z_{\mathbb A}\).
   By step 2,
   \(\Phi(p(x)) = \prod_i |s_i^n|^{l_i+\rho_i}\,\Phi(\mathrm{diag}(q) k)\), and
   \(\prod_i |s_i^n|^{l_i+\rho_i} = \prod_i |t_i|^{l_i+\rho_i}\) is the spherical weight of \(p(x)\)
   (`iwasawaWeight_borel_mul_compact`). Since \(\mathrm{diag}(q) k \in G_0\), step 3 gives the bound.
