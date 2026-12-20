# Coordinates and common conclusions for simple twisted examples

`SimpleTwist W n` packages data for the examples with trivial character
and $\tilde s=\widehat\theta$. It uses a subgroup $B$ of
$GL_n(\mathbb C)\times W$ with connected fibre at $1$, and a continuous
involution $\theta$ of the matrix group preserving the extension over $W$.
In the [doubled realization](../../Endoscopy/Data/Doubling.md) write
$d(x)=\operatorname{diag}(x,\theta(x))$ and let $S$ exchange the summands.
The ambient extension `L` and the endoscopic one `D.group` are exactly
\[
 \{(d(x),w):(x,w)\in B\},\qquad
 \{(d(x),w):(x,w)\in B,\ \theta(x)=x\}.
\]
`D` must be an `EndoscopicDatum` for this ambient group with $\tilde s=S$
and both cocycles trivial. In particular its dual group is the **connected**
centralizer. Requiring the full fixed subgroup here means that its fibre at
$1$ must actually be connected. This restriction is useful for the simple
symplectic dual and unitary torus examples. It does not characterize general
simple endoscopy.

## Two predicates

Use the notation of [Global](Global.md) and [Geometry](Geometry.md).
`SimpleGeometry` asks for ellipticity, connectedness of the fixed ambient
centre $U$, equality $V=\kappa_G=U^0\cap Z(\widehat H)$ for the fixed
endoscopic centre $V$, and
\[
 A=\widehat H U=\ker(A\longrightarrow\operatorname{Out}(\widehat H)),
 \qquad A=\operatorname{Aut}_{\widehat G}(H).
\]
It also asks for connectedness of $A/\widehat H$ and of `centralQuotient`,
the central lifts modulo the kernel of their map to $A/\widehat H$.

`SimpleValues` collects the numerical conclusions to be established in
these examples. Both continuous localization kernels have order one,
$\tau_1(G)=1$, $\tau_1(H)=2$, $j=2$, $k=1$, $c(\kappa_G)=2$, $b=1$,
$|O|=1$, and $\delta=1$, where $c$ counts connected components. The
coefficient formulas specialized here are
\[
 \begin{aligned}
 i_{\rm MW}&=j^{-1}c(A/\widehat H)^{-1}k\delta=1/2,\\
 \iota_{\rm Arthur}&=c(\kappa_G)^{-1} k b^{-1}|O|^{-1}=1/2,\\
 \iota_{\rm KS}&=\tau_1(G)c(\texttt{centralQuotient})^{-1}
 c(U^0\cap Z(\widehat H))|O|^{-1}\tau_1(H)^{-1}=1.
 \end{aligned}
\]
These are MW VI.6.2 p. 706, Arthur (3.2.4) p. 135 with the bar of
(3.2.2), and Kottwitz–Shelstad §7.4 p. 115 with Lemma 6.4.B p. 97.
Arthur p. 136 explains the change in the spectral determinant. Here $j$
is the absolute determinant of $1-\theta$ on the rational split character
space modulo its fixed space. The KS convention leaves the factor $j^{-1}$
out of the coefficient. Neither predicate is a hypothesis in `SimpleTwist`.

## Sources

- `arthur-2013-endoscopic-classification`, §3.2, printed pp. 133, 135–137, (3.2.2) and (3.2.4)–(3.2.6), SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.

- `moeglin-waldspurger-2016-twisted-stabilization-2`, VI.6.2, printed p. 706, first two displays, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, §7.4, printed p. 115, coefficient before (7.4.4), SHA-256
  `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`.
