# Restricting a p-adic twisted class to the splitting field

`PadicSplitting.Statement` treats the p-adic restriction of \(u_0\) in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, pp. 1252–1253. It includes the passage to an extension
on which the character has unramified coordinates in the fixed subgroup.

Let \(K/F\) be a finite Galois extension of p-adic fields. The
action on the root datum factors through \(\operatorname{Gal}(K/F)\)
and commutes with the based twist \(\theta\). Put
\[
  A=T/T^{\theta,0}, \qquad B=T/Z(\widehat G).
\]
For the differential \(d:A\to B\) induced by \(1-\theta\), take any
class \(x\) in `WeilLocalization.H10` for \(W_F\) with coefficients
`TwistedTerms.terms`. The group action uses the finite Galois quotient
of \(W_F\). The restriction of the first coordinate to its kernel is
`character x`.

Under inverse reciprocity on this kernel, the restriction is a
continuous equivariant character \(\chi:K^\times\to\ker d\). Here
inverse reciprocity means sending \(y\in W_K\) to
\(\operatorname{rec}_K(y)^{-1}\), where `reciprocityUnits` sends
geometric Frobenius to an element of order one. This inversion is the
convention of `finiteGaloisKernelReciprocity` and `NormPowerExtension`.
Reciprocity identifications in the statement are required to satisfy
`GeometricWeilReciprocityRelation`.

There are a finite abelian extension \(E/K\), Galois over \(F\), and
a continuous homomorphism \(\phi:\mathbb C^\times\to A\) with image
in \((\ker d)^{\operatorname{Gal}(K/F)}\) with the following property.
For every finite p-adic extension \(L/K\) admitting a \(K\)-embedding
of \(E\), there is a continuous character \(\eta:L^\times\to\mathbb C^\times\)
trivial on integral units such that the restriction along
\(W_L\to W_K\to W_F\) is
\[
  y\longmapsto\phi\big(\eta(\operatorname{rec}_L(y)^{-1})\big).
\]
The extra freedom in \(L\) uses transitivity of the norm and permits
realizing the field inside a completion. The conclusion supplies local
character data for extension by powers of the idèle norm.
