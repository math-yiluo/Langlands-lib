# The norm boundary of an elliptic transporter

`Langlands.Endoscopy.EllipticSL2.transporter` proves
[TransporterStatement](Transporter.md). The matrix convention is (2.2.1)
of T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
p. 53. Fact 3.3(2)–(3) and Example 3.4 on p. 61 describe the invariant and
the determinant sequence (`singapore-endoscopy-beyond-2024`, PDF pp. 66
and 74, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

## The label on the trace fibre

Let $F$ have characteristic zero, $K$ be a separable closure, and
$E=F(\eta)$ with $\eta^2=d$ nonsquare in $F$. Write $W$ for the Weil
restriction of $\mathbb G_m$ from $E$ to $F$, $T$ for the norm kernel,
and $j:T(K)\to W(K)$ for its inclusion. Take $a+b\eta$ of norm one with
$b\ne 0$, and put

$$
 \gamma=\begin{pmatrix}a&b\\db&a\end{pmatrix}.
$$

By [conjugacy](ConjugacyProof.md), every $\delta\in\mathrm{SL}_2(F)$ of
trace $\operatorname{tr}\gamma$ has the form $g\gamma g^{-1}$ for some
$g\in\mathrm{GL}_2(F)$. The surjective label of that theorem sends
$\delta$ to the class of $t=\det g$ modulo $N_{E/F}(E^\times)$ for every
such $g$. Its fibres are the rational $\mathrm{SL}_2(F)$ conjugacy classes.
Compose this label with the [norm boundary](../LocalDuality/NormBoundary.md)
equivalence `LocalDuality.normBoundary` to get $\operatorname{inv}$ with
the same fibres and image all of $H^1(F,T)$. The graph of the equivalence
gives `IsNormBoundary` for $t$. Since the scalar $t\in E^\times$ has norm
$t^2$, the cosets of $t^{-1}$ and $t$ agree (`inv_mod_norm`), giving the
other boundary formula as well.

## Comparing the cocycles

The homomorphism `weilMatrix` sends $W(K)$ to $\mathrm{GL}_2(K)$ by
combining `WeilGm.affineUnitsEquiv`, the [quadratic tensor
coordinates](Scheme.md) and the [matrix embedding](Matrix.md). For a point
$x$ to have matrix $M$, `weilMatrix_eq_iff` gives precisely the conditions

$$
 M_{11}=M_{00},\qquad M_{10}=dM_{01},\qquad
 x=1\otimes M_{00}+\eta\otimes M_{01}
$$

in tensor coordinates, with indices starting at zero and $d$ mapped into
$K$. The first row recovers the point. By `norm_tensorCoordinates` and
`det_matrix` the determinant computes the tensor norm. Galois acts on the
right tensor factor by `WeilGm.affineUnitsEquiv_naturality`. Applying this
to the expansion above proves equivariance for entrywise action on matrices.

Fix any $h\in\mathrm{SL}_2(K)$ with $h\gamma h^{-1}=\delta$, writing
rational matrices also for their images in $K$. Then $g^{-1}h$ commutes
with $\gamma$. As $b$ remains a unit, the [commutant calculation](RegularProof.md)
`commute_toGL_embed_iff` over $K$ supplies a quadratic unit with this
matrix. Transport it back through the coordinate equivalences to obtain
$w\in W(K)$. Its norm is $t^{-1}$, and rationality of $g$ gives

$$
 \operatorname{weilMatrix}(w^{-1}\sigma(w))
   =(g^{-1}h)^{-1}\sigma(g^{-1}h)=h^{-1}\sigma(h).
$$

Consequently `transporter_coordinates` identifies the equations in
`IsTransporterClass` for a cocycle $z$ with
$j(z_\sigma)=w^{-1}\sigma(w)$ for every $\sigma$. Any locally constant
representative satisfying these equations gives a boundary witness for
$t^{-1}$, so its class is $\operatorname{inv}(\delta)$. Conversely,
[`LocalDuality.NormBoundary.exists_cocycle`](../LocalDuality/NormBoundaryProof.md)
provides a locally constant
cocycle for this specific $w$. Its class is $\operatorname{inv}(\delta)$
by the same boundary graph, and its coordinates realize the required
matrix for the given $h$.
