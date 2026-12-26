# Proof of existence by maximizing the fixed Lie algebra

`Langlands.Endoscopy.MW.ellipticExtensionStatement` proves
`EllipticExtensionStatement`, the existence part of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.3 (3),
pp. 61–62. Here a maximality argument supplies the elliptic parameter
without choosing pinned simple root vectors.

## Choosing the parameter

Use `dualProductStatement` to choose the central normalization \(z\) and
to form extensions throughout the Weil-fixed central family. Fix a
Weil-fixed translate \(w\). Write \(K\) for the jointly fixed center of
the Levi dual. Among the parameters \(s=vwzD.s\) for \(v\in K\), choose
one for which
\[
  V_s=\{Y\in\operatorname{Lie}(\widehat G):sY=Ys\}
\]
has maximal real dimension. This is possible since the dimensions are
bounded natural numbers and the family is nonempty. Let \(E\) be the
extension for this parameter and set \(H=K\cap C(E.\mathrm{dual})\).

For \(Y\in V_s\), the entire line \(\exp(tY)\), \(t\in\mathbb R\),
lies in the connected dual centralizer of \(s\), namely
\(E.\mathrm{dual}\). Each \(h\in H\) commutes with this line and hence
with \(Y\). Thus \(V_s\subseteq V_{hs}\) and maximality gives equality.

## Centrality of the connected stabilizer

The subgroup \(H\) is closed and polynomially defined, being an
intersection of the Levi dual with matrix centralizers. For
\(X\in\operatorname{Lie}(H)\) we therefore have \(\exp(cX)\in H\) for
all \(c\in\mathbb C\). Also \(X\) commutes with \(s\) because every
member of \(K\) commutes with \(s\). The Lie algebra of the Levi dual
contains the adjoint of \(X\) and centralizes \(X\). Thus \(X\) is a
normal matrix. The continuous functional calculus gives a squarefree
annihilator of \(X\) by taking the product of the linear factors for its
distinct spectral values. Consequently \(X\) and its adjoint action
\(\operatorname{ad}X\) are semisimple.

If \(\operatorname{ad}X\) acts nontrivially on the complex Lie algebra of
\(\widehat G\), choose a nonzero weight \(\mu\). Its weight space is stable
under conjugation by \(s\), since this conjugation fixes \(X\) and
preserves the Lie algebra. Choose a nonzero vector \(Y\) there with
\(sYs^{-1}=bY\), where \(b\ne0\). Exponentiating the relation
\(XY=Y(X+\mu I)\) gives
\[
  \exp(cX)Y\exp(-cX)=\exp(c\mu)Y.
\]
Taking \(c=\log(b^{-1})/\mu\) puts \(Y\) in \(V_{\exp(cX)s}=V_s\).
The same equality of spaces holds for every real multiple of \(X\), so
\(Y\) commutes with the entire line \(\exp(tX)\). It follows that
\([X,Y]=0\), a contradiction.

Thus \(X\) centralizes the ambient Lie algebra. Connectedness and
generation by exponentials imply that \(\exp X\) is central in
\(\widehat G\). Exponentials cover a neighborhood of the identity in
\(H\), so \(H\cap Z(\widehat G)\) is open and closed in \(H\). It
contains \(H^\circ\).

## Using ellipticity of the smaller datum

Let \(S\) be the subgroup of \(E.\mathrm{dual}\) centralizing the full
extension \(E.\mathrm{group}\). Since \(K^\circ\) belongs to the
connected dual centralizer, \(S\) centralizes \(K^\circ\) and lies in
\(\widehat M\) by `IsJointLevi`. The connected intersection in
`dualProductStatement` gives \(S^\circ\subseteq D.\mathrm{dual}\).
This component commutes with \(D.\mathrm{group}\), so ellipticity of
\(D\) puts it in \(Z(\widehat M)\). A section in the smaller datum then
shows that it centralizes the whole Levi L-group. It also commutes with
the twist because it commutes with both \(s\) and its Levi factor. Thus
\(S^\circ\subseteq K\), and hence \(S^\circ\subseteq H^\circ\).
The centrality just proved is exactly what is needed for ellipticity of
\(E\).
