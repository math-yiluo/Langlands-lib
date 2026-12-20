# The elliptic SL₂ transporter and the norm boundary

`Langlands.Endoscopy.EllipticSL2.TransporterStatement` specializes the
invariant of T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis
on SL₂*, Fact 3.3 and Example 3.4, p. 61, to the coordinates of (2.2.1)
(`singapore-endoscopy-beyond-2024`, PDF pp. 66 and 74, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

Let $F$ have characteristic zero, $K$ be a separable closure of $F$,
$E=F(\eta)$ with $\eta^2=d$ nonsquare, and $T$ the norm-one torus of
$E/F$. Put $\gamma=M_d(a+b\eta)$ using [the matrix embedding](Matrix.md)
with $a+b\eta$ of norm one and $b\ne 0$. The statement asks for a
surjection from the [rational trace fibre](Conjugacy.md) of $\gamma$ in
$\mathrm{SL}_2(F)$ to $H^1(F,T)$ whose fibres are the rational
$\mathrm{SL}_2$-conjugacy classes. It characterizes the value at $\delta$
in two ways.

* For every $h\in\mathrm{SL}_2(K)$ with $h\gamma h^{-1}=\delta$,
  `IsTransporterClass` singles out exactly this value. The predicate
  requires a locally constant cocycle representing the class. For each
  $\sigma\in\operatorname{Gal}(K/F)$ put $M=h^{-1}\sigma(h)$. The
  equations $M_{11}=M_{00}$ and $M_{10}=dM_{01}$ use zero-based indices.
  Under the inclusion of $T(K)$ into $(E\otimes_F K)^\times$ the cocycle
  must be $1\otimes M_{00}+\eta\otimes M_{01}$.
* For every $g\in\mathrm{GL}_2(F)$ with $g\gamma g^{-1}=\delta$, the
  value is the [norm boundary](../LocalDuality/NormBoundary.md) of both
  $\det(g)^{-1}$ and $\det(g)$.

The inverse comes from the order of the transporters. After extending
scalars, $w=g^{-1}h$ commutes with $\gamma$. In the quadratic centralizer
its norm is its determinant $\det(g)^{-1}$, and
$w^{-1}\sigma(w)=h^{-1}\sigma(h)$ because $g$ is rational. The two norm
classes agree since the square of a rational scalar is its quadratic norm.
