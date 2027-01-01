# The inverse in the torus diagram

James Arthur, *A stable trace formula II. Global descent formulas*,
§5, pp. 69–71, proves the sign in (5.10) after reduction to a simply
connected derived group. The argument uses the sequence of tori
$R=T_{\mathrm{sc}}\to T\to D$ and the geometric points, geometric
adelic points and quotient of the latter by the former. `IsBoundary`
records the vertical connecting relation for the quotient column.
Both connecting maps use the convention $u\sigma(u)^{-1}$.

`TorusLift` isolates the inputs needed for this calculation over a
number field. The commutative group schemes have maps $i:R\to T$
and $p:T\to D$. On geometric adelic points $i$ is injective with
image the kernel of $p$. A locally constant Galois cocycle $\mu$ in
$T(\bar F)$ and $t$ in the geometric adelic points of $T$ satisfy
$p(\mu(\sigma))=p(t)\sigma(p(t))^{-1}$ after diagonal inclusion.
Assume $T$ affine and locally of finite type and $D$ affine for the
full calculation. No surjectivity on rational points is needed.

Exactness gives a unique preimage $w(\sigma)$ under $i$ of
$\mu(\sigma)(t\sigma(t)^{-1})^{-1}$. Local constancy follows by
injectivity and local constancy of the adelic orbit map. The cocycle
identity follows after applying $i$ by equivariance and cancellation.
Projection of $w$ defines `ν` in `TorusAdeleH1 F R`.

The class $d$ of $p(t)$ modulo diagonal points is fixed. Its horizontal
connecting image is the class `projected` of $p\circ\mu$, by
injectivity of the diagonal of $D$. In the quotient column, $\mu$
disappears and the image of $w$ is the coboundary of the class of
$t^{-1}$. Consequently $d^{-1}$ has vertical boundary `ν` and horizontal
boundary `projected`$^{-1}$. This is `inverse_boundary`. The result
concerns these connecting maps and does not assume or establish the
reduction by a central extension or a duality pairing.
