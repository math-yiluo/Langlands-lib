# The integral torus correction in the change of diagram

`DiagramWeylChangeStatement` gives the change of diagram in
Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.2,
pp. 149–150, starting with the unramified diagram with \(g_1=1\).
The diagram relations used here are those in *L’endoscopie tordue
n’est pas si tordue*, manuscript of 15 May 2006, p. 26, (3)–(6).
The unramified condition on the representatives is in §4.6, p. 50.

Take a [geometric Weyl move](DiagramIntegralWeyl.md) with actions
\(w,w'\) on the reference tori. The statement supplies compatibility
of the [changed projection](DiagramWeylQuotient.md) and existence of
integral lifts. For **every** such choice of lifts the following
identities hold.

Write \(g,n,a\) for the images in \(M_{\rm SC}\) of \(g_0\), the
representative in the fixed group cover, and the representative in the
cover of \(M_\eta\). Write \(m\) for the endoscopic lift. Set
\[
 t=n^{-1}gag^{-1},\qquad t^\diamond=g^{-1}tg .
\]
The modified triple of conjugators is
\((m^{-1}h,ng_0,t^\diamond)\), where the second entry is formed
in the fixed group cover. The three entries and \(t\) are integral
over \(F^{\rm nr}\). `Change.pair` uses the same rational tori, maps
and integral models with the modified identifications and projection.

In the original group the image of \(t^\diamond\) lies in \(S\)
and that of \(t\) in \(T\). Indeed \(ng\) and \(ga\) act identically
on the fixed torus \(W\), whose centralizer is \(S\) in the original
position. Both torus points are integral by intersection. The
identification \(c\) carries the first to the second. In particular
the final conjugator acts on \(S\) by the identity over the geometric
field.

The product \(ngt^\diamond=ga\) takes the same twisted point \(\eta\)
to \(\nu\dot\theta\), since \(a\) centralizes \(\eta\). The convention
for `B.conj` uses the inverse of this product as its argument. Denoting
the projected torus point also by \(t\), one obtains
\[
  w^{-1}(\nu)=t\theta(t)^{-1}\nu .
\]
Consequently \(\xi'(\nu)=d'(e)\), where \(e\) is the original point
above \(\epsilon\).

`Change.family` records the two diagram equations throughout the torus.
For any reference point \(x\), set \(x'=\nu w(\nu^{-1}x)\).
The old product takes a twisted point to \(x\dot\theta\) exactly when
the new one takes it to \(x'\dot\theta\). For every geometric point
\(z\) of the endoscopic diagram torus,
\(\xi(x)=d(z)\) if and only if \(\xi'(x')=d'(z)\).
This follows from \(w^{-1}(x')=t\theta(t)^{-1}x\) and the kernel
description of \(\xi\).
