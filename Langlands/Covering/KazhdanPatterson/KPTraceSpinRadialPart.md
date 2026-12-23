# Spherical part of a spin radial function

Let \(C\) be a real spin cover with projection \(q\) and lifted polar
factor \(p\). To recover a function on the linear group from a spin radial
function, `radialSection` takes \(x=q(g)\) to \(p(g)^{-1}g\) in the cover.
Its projection is the positive definite part of \(x\).

Any two lifts differ by left multiplication by an element over the identity.
Equivariance of \(p\) under lifted orthogonal matrices cancels this factor.
Thus `radialSection_proj` holds for every choice of \(g\). Continuity follows
from the quotient map property of \(q\). If \(F\) is compactly supported,
the support of its composition with `radialSection` lies in the product of
the orthogonal group with the projected closed support of \(F\).

Suppose now that the rank is positive and \(F\) is positive spin radial.
Multiplying \(x\) on the left and right by orthogonal matrices changes
`radialSection` only by conjugation by a lift of the right factor.
Hence \(f=F\circ\mathrm{radialSection}\) is biinvariant under the
orthogonal group. `IsPositiveSpinRadial.factor` proves
\[
  F(g)= C.\mathrm{coefficient}(g)\,f(q(g)).
\]
On the positive determinant component write \(g=k a l\) by Cartan
decomposition with \(a\) the canonical lift of a positive diagonal matrix.
Cyclic symmetry puts \(lk\) on the left of \(a\) for both \(F\) and the
coefficient. This product lies in the spin subgroup, so the diagonal
spin trace identity applies. The radial section of \(q(g)\) is conjugate
to \(a\), and \(p(a)=1\). On the negative component both sides vanish.
For continuous compactly supported \(F\), `IsPositiveSpinRadial.exists_test`
packages this factorization using `RealSpinCover.test`.
