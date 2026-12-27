# Regular Lie elements in stable classes and products

Let \(F\) be a nonarchimedean local field of characteristic zero. Work
with connected reductive affine groups locally of finite type over \(F\).
For a rational Lie element \(x\) write \(m_H(x)\) for `adZeroMultiplicity`,
the least exponent with nonzero coefficient in the characteristic
polynomial of \(\operatorname{ad}(x)\).

`RegularProductsStatement` gives the following three results.

1. `LieKernel.Regular H x` holds exactly when \(m_H(x)\) is minimal among
   all rational Lie elements. Regularity here includes nonvanishing of
   the Lie discriminant and representation of the full group centralizer
   by a maximal torus.
2. Conjugacy after extension to any field \(K/F\) preserves \(m_H\) and
   regularity of rational elements.
3. Let \(e:\mathfrak h(F)\to\mathfrak l(F)\times\mathfrak r(F)\) be a
   continuous linear equivalence preserving brackets. If \(e(y)=(a,b)\),
   then \(m_H(y)=m_L(a)+m_R(b)\), and \(y\) is regular exactly when both
   \(a\) and \(b\) are regular.

These are derived results for the product transfer calculation in AGIKMS,
*Local Intertwining Relations and Co-tempered A-packets of Classical Groups*,
Appendix D.3. Together they allow the regularity tests on a product stable
class to be checked on a single representative before projection.
