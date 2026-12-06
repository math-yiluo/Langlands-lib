# Smooth bumps and compact convolution on the norm-one section

The norm-one section of the real similitude group consists of the points whose
multiplier has square one. The underlying real algebra element gives a
topological embedding of this section in the real algebra. Indeed, the
similitude identity recovers the multiplier from the product of the element
and its involute, and recovers the inverse element by multiplying the involute
by the multiplier. In finite linear coordinates this embedding lets a smooth
Euclidean bump restrict to a nonnegative function that equals one at the given
point and has compact support in any prescribed neighborhood.

For a compact group \(K\), a continuous homomorphism \(\iota\) to the norm-one
section, a continuous weight \(a\), and a section function \(f\), the left
convolution is

\[
  (a*f)(g)=\int_K a(k) f\bigl(\iota(k)^{-1}g\bigr)\,d\nu(k).
\]

Its support lies in the product of the image of \(K\) with the support of \(f\).
When \(f\) restricts from a smooth function in real linear coordinates, left
multiplication acts in those coordinates by a continuous family of linear
maps. The compact parameter integral theorem then gives smoothness on the
section. For a fixed continuous \(f\), convolution is linear in \(a\).
Left invariance of \(\nu\) moves a left translate by \(\iota(z)\) to the left
translate of the weight by \(z\).

For a jointly continuous representation, integrating \(a*f\) against the
representation is the compact average with weight \(a\) composed with the
integrated action of \(f\). The proof applies Fubini to a continuous integrand
supported on a compact subset of the product and then translates the
section variable using its left invariant measure. These are the bump
and convolution identities used to construct a test function with nonzero
character trace on the real similitude group.
