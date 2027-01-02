# The rational orbit test by the adelic Lie obstruction

`LieObstructionStatement` works over a number field $k$ in `Type`, with
$G$ affine and locally of finite type. Take `r : RegularDatum k G` satisfying
`r.IsRegularElliptic`. Thus the quasi-split reference carries a strongly
regular point with elliptic centralizer torus, the derived groups are
simply connected and the geometric identification $\psi$ from the
reference to $G$ has inner discrepancies with derived lifts.
Let $X$ be a Lie vector over $\bar k$ forming a `StableLiePair` with
`r.geometricPoint`. This includes simultaneous Galois conjugacy and equal
stabilizers over $\bar k$ and $B=\bar k\otimes_k\mathbb A_k$.

Take any adelic Lie vector $Y$ conjugate to $X$ over $B$. In
`HasLieFirstClass` a derived element $g$ over $B$ carries $Y$ back to $X$.
For each $\sigma$ take a derived discrepancy $h_\sigma$ for $\psi$.
The image of $g\,\sigma(g)^{-1}h_\sigma$ in $G(B)$ must equal the
transport of a point of the preimage torus $T_1$ over $B$.
The residues of these torus points modulo $T_1(\bar k)$ must form a
locally constant cocycle $z$. The Lie class is $[z]^{-1}$.
`HasLieObstruction` evaluates this class by `HasAdelicTorusValue` on the
Kottwitz group $\mathfrak K$ of locally liftable points.

The first class and character $\chi_Y$ exist uniquely, and $\mathfrak K$
is finite. The character is invariant under $G(\mathbb A_k)$ and is
trivial exactly when the adelic orbit of $Y$ contains a rational Lie
vector geometrically conjugate to $X$. For every finite enumeration,
$$
\frac{1}{|\mathfrak K|}\sum_{\kappa\in\mathfrak K}\chi_Y(\kappa)
=\mathbf 1_{\{Z\mid\mathrm{InLieLocalization}(X,Z)\}}(Y).
$$

This is a derived version of the rationality test in Waldspurger,
*Le lemme fondamental implique le transfert* (1997), §10.2,
pp. 213–214, for the sum in §10.9, p. 224. The inverse accounts for
the right action in `RegularDatum.HasFirstClass`. In the paper's
coordinates $\varphi=\psi^{-1}$, with $\sigma(\varphi)\varphi^{-1}
=\operatorname{Ad}u_\sigma$, take $g=\psi(x^*)$ and
$h_\sigma=\psi(u_\sigma^{-1})$ in the ambient group. Then
$(g\,\sigma(g)^{-1}h_\sigma)^{-1}=
\psi(\sigma(x^*)u_\sigma(x^*)^{-1})$, the order used on p. 213.
The statement uses the Library's arithmetic Tate–Nakayama convention.
It assumes the companion point and geometric adelic conjugacy.
It gives no construction of either from placewise data.
