# Product formula for the corrected twisted factors

`Global.Twisted.ProductStatement` formulates Lemma 7.3.A and Corollary
7.3.B of Kottwitz and Shelstad, *Foundations of twisted endoscopy*
(`kottwitz-shelstad-1999-foundations-twisted-endoscopy`), pp. 109–112,
and the absolute normalization on pp. 112–113. The correction is from
Kottwitz and Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer* (`kottwitz-shelstad-1201-5658-v1-pdf`), §§5.2–5.4.
All products below have only finitely many factors different from one.

The setting and inputs are detailed in [GlobalTwisted](GlobalTwisted.md).
Take two global references $a,b$ for one family of matches, with global
splitting, restricted-root and determinant data. Supply the relative
complexes, cycle identifications and adjoint maps in (7.3.6)–(7.3.7).
The three explicit `Localization.Compatible` hypotheses express the
localization law of global duality for the two splitting complexes and
the relative complex, on arbitrary cycles. This is the input used in
(7.3.4)–(7.3.5), with the pairing of Appendix C, (C.2.2). The adjusted
splitting term is the one in §§2–3 of the 2012 paper. The finite-place
factors come from `Langlands.Endoscopy.TwistedTransferFactor.Absolute`.
The same signs at infinity use `Langlands.Endoscopy.Transfer.Conventions`.

Write $B(x)=\langle \mathrm{obs}(\delta_x),\kappa_x\rangle$ in (C.2.2),
$B_D=B$ and $B'=B^{-1}$. The conclusions include

$$\prod_v\Delta^{\rm new}_{I,v}(a)=\prod_v\Delta_{II,v}(a)
 =\prod_v\Delta_{IV,v}(a)=1,\qquad
 \prod_v\Delta_{III,v}(a,b)=B(a)/B(b).$$

For any two matches $x,y$ the product of the two corrected raw relative
factors at one place equals $(\Delta_{IV,v}(x)/\Delta_{IV,v}(y))^2$.
For either convention $n$, with $R_{n,v}$ denoting the raw relative factor,

$$\prod_v R_{n,v}(a,b)=B_n(a)/B_n(b),\qquad
 \Delta_{\mathbb A,n}(a;b)=B_n(a).$$

For the remaining conclusions take local absolute factors $\Delta_v$ on
matches with ratios $R_{n,v}$, in the sense of §5.1. For an arbitrary
adelic match $x$ the finite support of $R_{n,v}(x,a)$ implies that of
$R_{n,v}(x,b)$ and the two global normalizations agree at $x$.
The finite support relative to the first reference here is explicit. In
§7.3 this is where strong regularity as an adelic point of the regular open
set is used.

One can choose local absolute factors whose values at $b$ are one except
possibly at a single prescribed place and have product $B_n(b)$. For **any**
local absolute factors with product $B_n(b)$ at $b$, their product at $a$
is $B_n(a)$. At every adelic match with finitely supported relative terms
at $b$ the product formula reads

$$\prod_v \Delta_v(x)=\Delta_{\mathbb A,n}(x;b).$$

This last normalization condition fixes the scalar ambiguity in each
family collectively. It does not require the scalar at each place to be
one.
