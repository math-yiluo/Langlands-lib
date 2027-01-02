# Proof of the adelic transporter criterion

`adelicBoundary` proves [AdelicBoundaryStatement](AdelicBoundary.md).
Write $B=\bar k\otimes_k\mathbb A_k$ and let $d\in G(B)$ be the
image of the geometric transporter. Naturality of the adjoint action
gives $\operatorname{Ad}(d)X_B=Y_B$. On $B$-points the representing
inclusion is injective with image the stabilizer of $X_B$, and
$i(z_\sigma)=d^{-1}\sigma(d)$ after extending coefficients.

An adelic transporter extends to a fixed element $h\in G(B)$.
Then $d^{-1}h=i(t)$ for some $t\in T(B)$. Applying $i$ shows that
$z_\sigma=t\sigma(t)^{-1}$ over $B$.

Conversely, suppose a cohomologous $w$ becomes a coboundary
$y\sigma(y)^{-1}$. Write $z_\sigma=a^{-1}w_\sigma\sigma(a)$.
The image of $a^{-1}$ times $y$ gives a trivialization $t$ of $z$.
Then $d\,i(t)$ still carries $X_B$ to $Y_B$ and is fixed by Galois.
`Stabilization.TwistedElliptic.exists_extend_of_fixed` descends it to
an adelic group point. The adjoint equation descends by injectivity of
the Lie kernel map for the inclusion $\mathbb A_k\to B$.
