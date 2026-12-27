# Elliptic cancellation in the full Levi order

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.10, printed pp. 1080–1081, apply the chamber identity for a fixed bottom Levi $M$. In IX.5.14, p. 1085, $M$ varies in a simultaneous induction. `LeviCancellationStatement` relates the two indexing conventions and gives the vanishing of the elliptic height coefficients on compact values used there.

Use the fixed Haar coordinates of [ChamberCancellation](ChamberCancellation.md). The leading row $\psi_G=\phi^{rat,G}_M$ is zero unless $M\le G$, and $\psi_M$ is projection followed by the compact inclusion $j$. `upperSystem` restricts the compact constant terms $C.c\phi$ to $[M,\infty)$. The recursive difference `rationalTheta` on tests agrees on that interval with the one computed in the full order, even before descent.

`EllipticHeights` collects the following inputs, all at $M$.

* The $\omega_P$ form a chamber partition. The linear forms $B(\pi,\mu,X)$ model the shifted height coefficients for elliptic tempered $\pi$. They are independent of $\mu$ on the compact image, where at zero shift they give continuous integrable functions of $X$ with integrable Fourier transform.
* The finite type subspaces cover every test space, and compact constant terms into $L\ge M$ from $G>L$ carry each such subspace into the quotient image of one finite type subspace.
* For $G>M$ and each finite set of types, sufficiently deep shifts $\nu_P$ give an invertible height function in the sense of `InvertibleHeight`,
  $$U(X)=\sum_P\omega_P(X) B(\pi,\nu_P,X)(\psi_G f).$$
  Its positive Fourier transform equals the transform of $X\mapsto B(\pi,0,X)(j(C.c\phi_{M,G} f))$. The phase is $+2\pi i\langle X,t\rangle$ in self-dual coordinates.

If the smaller recursive rows at $M$ descend and ${}^c\theta^{rat,G}_M(f)=j(q)$ with $G>M$, then $B(\pi,0,X)(j(q))=0$ for every $\pi,X$. The analytic assertions on the leading terms are assumptions. The theorem does not assert that these coefficients separate the cuspidal subspace.
