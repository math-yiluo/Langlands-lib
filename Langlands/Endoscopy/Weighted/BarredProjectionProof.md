# Surjectivity of the barred projection

`barredProjection` proves `BarredProjectionStatement` in the coordinates of
`Langlands.Endoscopy.Weighted.BarredProjection`. The three arrows occur in
J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3 (15),
p. 163, and the product with the full target centre occurs on p. 165.
The component calculation is the analogue of §1.6 (2), p. 110
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).

Write $S^0$ for `dualNeutral` of a subgroup $S$, and $a$ for the adjoint
projection. The two Levi presentations give, by `leviCenterProduct`, integral
character equations for $R,L,R_{\rm ad},L_{\rm ad}$. Such equations for $F$
are part of the data. Consequently `realDualTorus` identifies each of the
five identity components with the subtorus of its real directions. It takes
sums to products and restriction of directions to the image of the subtorus.
Applying these facts to `Spans`, `restrictR` and `restrictL` gives
$$
R^0=\tau(F^0)L^0,\qquad a(R^0)=R_{\rm ad}^0,\qquad a(L^0)=L_{\rm ad}^0.
$$
In particular $L^0\subseteq R^0$, and taking images gives
$L_{\rm ad}^0\subseteq R_{\rm ad}^0$.

For a homomorphism $f$ of commutative groups with $N\subseteq P$ and
$f(N)\subseteq K$, the equality $Q=f(P)K$ gives an `OntoCenterQuotient`
from $P/N$ to $Q/K$. Indeed `Subgroup.mem_sup` writes each $y\in Q$ as
$f(x)k$ with $x\in P$ and $k\in K$, so $f(x)^{-1}y=k$. This proves the
first arrow with trivial source denominator. For the second, $a(R^0)$
already contains $L_{\rm ad}^0$ and equals the target numerator. For the
third, the map is the identity on representatives, and `leviCenterProduct`
gives $R_{\rm ad}=L_{\rm ad}R_{\rm ad}^0$.

To compose the surjections, map the first product through $a$. The composite
$a\circ\tau$ is `τad` by precomposition on characters. Thus
$$
R_{\rm ad}^0=L_{\rm ad}^0\tau_{\rm ad}(F^0),\qquad
R_{\rm ad}=L_{\rm ad}\tau_{\rm ad}(F^0),
$$
since $L_{\rm ad}^0\subseteq L_{\rm ad}$. Replacing $F^0$ by $F$ enlarges
the product. Under the additional inclusion $\tau_{\rm ad}(F)\subseteq
R_{\rm ad}$, both factors lie in $R_{\rm ad}$, so equality still holds.
