# The polynomial of the normalized unitary position values

Fix a place \(w\) of \(K\) above \(p\), with inertia degree \(f_w\). For
\(0\le k<n\), the position cocharacter \(\lambda_{w,k}\)
(`positionCocharacter`, from `KottwitzPrincipalSeries`) has multiplier
exponent zero, so it lies in the lattice \(\Lambda_0\) of unitary
cocharacters. Over the complex group algebra \(\mathbf C[\Lambda_0]\), the
definition `unitaryPositionPolynomial E n w` is the monic polynomial
\[
P_w(X)=\prod_{k=0}^{n-1}\bigl(X-a_{w,k}[\lambda_{w,k}]\bigr),\qquad
a_{w,k}=(\sqrt p)^{f_w(n-1-2k)}
\]
(`unitaryPositionFactor`), where \(\sqrt p\) is the positive real square
root of \(p\).

The statement `UnitaryPositionPolynomialStatement c` has two parts.

1. For every \(w\) and \(j\), the coefficient \(b\) of \(X^j\) in \(P_w\),
   viewed in the complex algebra of the full local cocharacter lattice, has
   twisted Weyl coefficients (`HasTwistedCoefficients weylAct
   chartWeylFactor`): for every local Weyl element \(s\) and cocharacter
   \(\lambda\),
   \[
   b(s\lambda)=(\sqrt p)^{\operatorname{weylExponent}(s,\lambda)}\,b(\lambda).
   \]
2. For every homomorphism \(\xi\) from the unitary torus of the chart to
   \(\mathbf C^\times\) and every \(w\), applying the evaluation
   \(\mathbf C[\Lambda_0]\to\mathbf C\) at \(\xi\)
   (`unitaryCocharacterEvaluation c ξ`) to the coefficients of \(P_w\) gives
   \[
   \prod_{k=0}^{n-1}\bigl(X-\xi(\lambda_{w,k}(p))\,a_{w,k}\bigr),
   \]
   whose roots, with multiplicity, are the normalized position values
   `unitaryPositionValue c (complexSqrtPrime p) ξ w k`.

The polynomial packages `positionCocharacter` and `unitaryPositionValue` as
elementary symmetric expressions. Its coefficient relation reflects two facts
from `KottwitzPrincipalSeries`: a Weyl element \(s\) sends
\(\lambda_{w,k}\) to \(\lambda_{w,s_w(k)}\) (`weylAct_positionCocharacter`),
and \(\operatorname{weylExponent}(s,\lambda_{w,k})=2f_w(k-s_w(k))\)
(`weylExponent_positionCocharacter`), which is the exponent relating
\(a_{w,s_w(k)}\) to \(a_{w,k}\).
