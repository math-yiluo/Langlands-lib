# The endoscopic Levi of a product datum

`Langlands.Endoscopy.MW.ProductLeviStatement` gives the matrix form of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3 (1), p. 60, and compares it with I.3.4, pp. 62–63.

Let \(M\) be a twisted dual subgroup in a common matrix model, \(D\) an
endoscopic datum of \(M\), and \(E\) an ambient extension. The parameter
of \(E\) differs from that of \(D\) by left multiplication by an element
of \(Z(\widehat M)\). Its L-subgroup is the product of the connected
ambient dual centralizer of its parameter with the L-subgroup of \(D\).
These are the parameter and group conditions of the forward construction.

Use a monomorphic matrix representation of a smooth connected affine
complex group realizing \(\widehat G'=E.\mathrm{dual}\). Suppose a split
subtorus has matrix image \(A\) in the jointly fixed center of \(M\),
with \(Z_{\widehat G}(A)=\widehat M\). The theorem proves the joint Levi
condition for \(M\) and the full intersection identities
\[
 \widehat M'=Z_{\widehat G'}(A)=\widehat G'\cap\widehat M,
 \qquad \mathcal M'=\mathcal G'\cap\mathcal M.
\]
Here \(\widehat M'\) and \(\mathcal M'\) are the dual and the subgroup
of \(D\). In particular \(\mathcal M'\) presents a `DatumLevi` of \(E\).

The reverse commutant attached to this Levi lies in \(\mathcal M\).
It equals \(\mathcal M\) exactly when \(D\) is elliptic, equivalently when
\[
 Z(\widehat M')^{\Gamma,0}=Z(\widehat M)^{\Gamma,\widehat\theta,0}.
\]
This recovery assertion is a consequence of the two commutant descriptions.
The result assumes the indicated torus in the complex realization. It does
not assert rational relevance or construct the quasi-split group over the
local field.
