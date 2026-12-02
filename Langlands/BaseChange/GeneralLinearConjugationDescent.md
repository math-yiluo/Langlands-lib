# Two-block descent for conjugation integrals on `GL_n(F)`

Let \(F\) be a nonarchimedean local field, \(G = \mathrm{GL}_n(F)\),
\(K = \mathrm{GL}_n(\mathcal O)\) (`TwistedVanDijk.integralGL F n`), \(\sigma\) the
logarithmic matrix height `matrixHeight`, and \(P = MU\) a standard upper block
parabolic for a block shape \(B\), with Levi embedding \(m \mapsto \mathrm{lev}(m)\)
(`B.leviEmbedding F`) and unipotent radical \(U\) (`B.unipotentSubgroup F`). Let
\(\delta\) be the modulus `LocalFieldData.leviModulus (LocalFieldData.ofInstances F) B`
and \(D_{\mathrm{rel}}(m) = \det(1 - \mathrm{Ad}(m)^{-1}; \mathfrak g/\mathfrak m)\)
(`relativeParabolicDiscriminant B F m`).

All integrals below are lower Lebesgue integrals in \([0,\infty]\), written
\(\int^-\). For a real number \(a\), \(\operatorname{ofReal}(a)\) is its
nonnegative part as an element of \([0,\infty]\) (`ENNReal.ofReal`).

## Statements

**Heights.**

- `entryNorm_le_one_of_mem_integralGL`, `matrixHeight_mul_of_mem_integralGL`:
  elements of \(K\) have integral entries, and \(\sigma(gk) = \sigma(g)\) for
  \(k \in K\).
- `abs_leviEmbedding_apply_le_mul`, `abs_leviEmbedding_apply_le_mul_left`: for
  \(u \in U\), every entry of \(\mathrm{lev}(m)\) is bounded in absolute value by the
  same entry of \(\mathrm{lev}(m)u\), and of \(u\,\mathrm{lev}(m)\).
- `matrixHeight_leviEmbedding_le_mul`: \(\sigma(\mathrm{lev}(m)) \le \sigma(\mathrm{lev}(m)u)\)
  for \(u \in U\).
- `matrixHeight_le_leviEmbedding`: \(\sigma(m_i) \le \sigma(\mathrm{lev}(m))\) for every
  block.
- `matrixHeight_conj_le`: \(\sigma(y^{-1}ty) \le 2\sigma(y) + \sigma(t)\).

**Weights.** `one_add_rpow_neg_add_le`: if \(0 \le m \le y\), \(t, w \ge 0\),
\(w \le 2y + t\) and \(d, d' \ge 0\), then
\[
(1+y)^{-(d+d')} \le 2^{d'}(1+t)^{d'}\,(1+m)^{-d}(1+w)^{-d'} .
\]

**Radical fibre.** `lintegral_radical_conj_eq`: for \(B\) with at most two blocks,
\(a, d \in M\) with \(D_{\mathrm{rel}}(d) \ne 0\), \(x = a^{-1}da\), the Haar measure
`orbitalDescentRadicalHaar` on \(U\) and measurable \(g : G \to [0,\infty]\),
\[
\int_U^- g(u^{-1}\,\mathrm{lev}(x)\,u)\,du
= |D_{\mathrm{rel}}(d)|^{-1/2}\,\delta(x)^{1/2}\int_U^- g(\mathrm{lev}(x)\,v)\,dv .
\]

**Descent.** `lintegral_conj_leviEmbedding_le`: assume \(n > 0\), \(B\) has at most two
blocks, \(\mu_G\) is the Haar measure with \(\mu_G(K) = 1\), \(\mu_M\) a Haar measure on
\(M\) giving \(\prod_i \mathrm{GL}_{n_i}(\mathcal O)\) volume one, and \(\xi \ge 0\) a
continuous function on \(G\) invariant under conjugation by \(K\). Use
`orbitalDescentRadicalHaar` on \(U\). Let \(\Phi : M \to \mathbb R\) be arbitrary and
let \(d, d', c \ge 0\) satisfy the constant-term estimate
\[
\delta(x)^{1/2}\int_U^- \operatorname{ofReal}\!\left(
  \xi(\mathrm{lev}(x)v)(1+\sigma(\mathrm{lev}(x)v))^{-d'}\right)\,dv
\le \operatorname{ofReal}\!\left(c\,\Phi(x)\right)
\qquad (x \in M).
\]
Then for every \(t \in M\) with \(D_{\mathrm{rel}}(t) \ne 0\),
\[
\begin{aligned}
&\int_G^- \operatorname{ofReal}\!\left(\xi(y^{-1}\mathrm{lev}(t)y)
      (1+\sigma(y))^{-(d+d')}\right)\,d\mu_G(y) \\
&\qquad\le
   \operatorname{ofReal}\!\left(2^{d'}(1+\sigma(\mathrm{lev}(t)))^{d'}\,c\right)
   |D_{\mathrm{rel}}(t)|^{-1/2}
   \int_M^- \operatorname{ofReal}\!\left((1+\sigma(\mathrm{lev}(m)))^{-d}
     \Phi(m^{-1}tm)\right)\,d\mu_M(m).
\end{aligned}
\]

The estimate adapts Harish-Chandra's descent of orbital integrals through the
constant term to conjugation integrals weighted by \((1+\sigma(y))^{-d}\).
Clozel uses orbital descent in the proof of Corollary 2 of *Invariant harmonic
analysis on the Schwartz space of a reductive p-adic group* (1991), printed
p. 106. The change of variables on \(U\) is the one of Henniart and
Lemaire, *Changement de base et induction automorphe pour \(\mathrm{GL}_n\) en
caractéristique non nulle* (2011), II.4.5, in the case of the trivial automorphism.

## The implemented proof

**Heights.** Integral matrices have entries of absolute value at most one
(`Jacquet.residueNormalizedAbsoluteValue_le_of_valuation_le`), so right
multiplication by \(K\) changes neither the largest entry of \(g\) nor that of
\(g^{-1}\) (`matrixHeight_mul_of_entryNorm_le_one`). For \(u \in U\), the diagonal
blocks of \(u\) are identity matrices (`BlockShape.mem_unipotentSubgroup_iff`), and
\(\mathrm{lev}(m)\) vanishes off the diagonal blocks. Expanding the matrix product
in block coordinates shows that \(\mathrm{lev}(m)u\) and \(u\,\mathrm{lev}(m)\) agree
with \(\mathrm{lev}(m)\) on the diagonal blocks. Applied to \(\mathrm{lev}(m)u\) and to
\((\mathrm{lev}(m)u)^{-1} = u^{-1}\mathrm{lev}(m^{-1})\), this bounds the entry norms of
\(\mathrm{lev}(m)^{\pm1}\) by those of \((\mathrm{lev}(m)u)^{\pm1}\). The block entries of
\(m_i^{\pm1}\) are entries of \(\mathrm{lev}(m)^{\pm1}\)
(`BlockShape.leviEmbedding_apply_same`). The conjugation bound is subadditivity
(`matrixHeight_mul_le`) and \(\sigma(y^{-1}) = \sigma(y)\).

**Weights.** Split \((1+y)^{-(d+d')} = (1+y)^{-d}(1+y)^{-d'}\). The first factor is at
most \((1+m)^{-d}\). For the second, \(1 + w \le 1 + 2y + t \le 2(1+t)(1+y)\), and
`one_add_rpow_neg_le_of_le_mul` gives \((1+y)^{-d'} \le (2(1+t))^{d'}(1+w)^{-d'}\).

**Radical fibre.** With \(\sigma = 1\), \(E = F\) and `isCyclicAlgebra_one`, the
Library's `map_twistedRadicalFibre_of_twistedConj` says that the map
\(u \mapsto \mathrm{lev}(x)^{-1}u^{-1}\mathrm{lev}(x)u\) (`twistedRadicalFibre`) carries
`orbitalDescentRadicalHaar` to \(|D_{\mathrm{rel}}(d)|^{-1/2}\delta(x)^{1/2}\) times
itself. Here \(x = a^{-1}da\), since `leviAut 1 B` is the identity. The twisted
discriminant for \(\sigma = 1\) is \(D_{\mathrm{rel}}\)
(`twistedRelativeParabolicDiscriminant_one`). Since
\(u^{-1}\mathrm{lev}(x)u = \mathrm{lev}(x)\cdot\mathrm{fibre}(u)\), the integral transforms by
`lintegral_map`.

**Descent.** The Iwasawa decomposition \(dg = dm\,du\,dk\)
(`TwistedVanDijk.iwasawa_measure_eq`, with the normalized Haar measure of \(K\))
writes the integral over \(G\) as an integral over \(M \times U \times K\) of the
integrand at \(\mathrm{lev}(m)uk\). Conjugation invariance of \(\xi\) under \(K\) and
\(\sigma(gk) = \sigma(g)\) remove \(k\). For \(y = \mathrm{lev}(m)u\), put
\(w = y^{-1}\mathrm{lev}(t)y = u^{-1}\mathrm{lev}(m^{-1}tm)u\). Then
\(\sigma(\mathrm{lev}(m)) \le \sigma(y)\) and \(\sigma(w) \le 2\sigma(y) + \sigma(\mathrm{lev}(t))\),
so the weight inequality bounds the integrand by
the `ofReal` of \(2^{d'}(1+\sigma(\mathrm{lev}(t)))^{d'}
(1+\sigma(\mathrm{lev}(m)))^{-d}\,\xi(w)(1+\sigma(w))^{-d'}\).
The radical fibre with \(a = m\), \(d = t\) turns the \(U\)-integral into
\(|D_{\mathrm{rel}}(t)|^{-1/2}\) times the normalized constant-term integral
at \(x = m^{-1}tm\). Apply the bound \(\operatorname{ofReal}(c\,\Phi(x))\).
Since \(c\) and the weights are nonnegative, `ENNReal.ofReal_mul` gives the
displayed product of the constant and the integral of the weighted majorant.
