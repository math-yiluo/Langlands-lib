# Inverting the invariant map on an affine complement

`Langlands.Endoscopy.Tempered.transverseSection` proves
[`TransverseSectionStatement`](TransverseSectionStatement.md). Choose a continuous linear right inverse $r$
of $q$, possible since the target is finite dimensional. Put $a(b)=x+r(b)$.
The strict derivative of $\chi\circ a$ at zero is the identity. The strict
inverse function theorem gives a local inverse $w$ at $\chi(x)$. Then
$\eta=a\circ w$ has the required base value, continuity and section property.

To see the conjugacy assertion consider
$$
 f(m,b)=e(m)^{-1}\cdot a(b).
$$
After applying $i$, this agrees near zero with
$\exp(-i(m))(i(x)+i(r(b)))\exp(i(m))$. The exponential addition formula
for opposite elements in the convergence ball gives the inverse factor.
The product rule and the strict derivative of the exponential at zero give
strict derivative $i(d(m)+r(b))$ for this expression. The linear embedding
$i$ therefore gives strict derivative $d(m)+r(b)$ for $f$ itself.

This derivative is onto, since $z-r(q(z))$ belongs to $\ker q$ and hence
is $d(m)$ for some $m$. The surjective form of the strict inverse function
theorem gives $f_*(\mathcal N(0))=\mathcal N(x)$ for the neighborhood
filters. For sufficiently small $(m,b)$ we have $e(m)^{-1}\in K$ and
$w(\chi(a(b)))=b$. Invariance gives $\eta(\chi(f(m,b)))=a(b)$, proving
the required conjugacy throughout a neighborhood of $x$.
