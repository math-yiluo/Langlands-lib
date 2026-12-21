# The point $s_T$ for the elliptic torus of SL₂

Fix $E/F$ quadratic in characteristic zero, an embedding $\tau:E\to K$ in a
separable closure, and a continuous homomorphism $q:W\to\operatorname{Gal}(K/F)$
with dense image. Put $T=\operatorname{Res}^1_{E/F}\mathbf G_m$ and
$Y=X_*(T_K)$. This specializes Langlands–Shelstad, *On the definition of
transfer factors*, §3.1, to the datum of Kaletha, *Lectures on the Stable
Trace Formula with Emphasis on SL₂*, Examples 3.14 and 3.37.

`SL2EllipticTorus.quadraticDualTorus` is the `DualTorusEmbedding` for
`quadraticDatum`. The image of `dualEmbedding` is the entire endoscopic dual
group, so the centralizer condition follows from the range equality. The
embedding sends `quadraticKappa` to the datum element. Uniqueness of the
preimage therefore gives `quadraticDualTorus_sT`. The character is independent
of the chosen embedding of $E$, by `quadraticKappa_independent`.

The lift $(\operatorname{weylHom}(w),w)$ belongs to the endoscopic subgroup
and conjugates torus points as prescribed by the inverse cocharacter action.
To check `KillsCenter` on every cocharacter, suppose the diagonal matrix
$\operatorname{diag}(t,1,t^{-1})$ belongs to the ambient centre. Commuting it
with `upper 1` and comparing the entry in the first row and second column
gives $-2=-2t$, so $t=1$. The coordinate isomorphism then makes the original
torus point trivial.

For any equivariant additive map $r:Y'\to Y$, `quadraticFixedRestriction`
uses `DualTorusEmbedding.fixedRestriction`. Its continuity hypothesis holds
because the coordinates of the orbit of the quadratic sign are constant.
The resulting fixed point has value
\[
   (-1)^{c_\tau(r(y))} \qquad (y\in Y'),
\]
where $c_\tau$ denotes `quadraticCoordinate`. The map $r$ and its equivariance
are inputs, so the formula applies in particular after supplying a cocharacter
map for a chosen simply connected covering torus.
