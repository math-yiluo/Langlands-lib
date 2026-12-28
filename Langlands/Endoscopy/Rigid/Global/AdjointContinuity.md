# Local constancy of the ordinary adjoint cocycle

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.3 (pp. 64–65) uses an ordinary Galois cocycle for a fixed representative of the inner class. `IsGeometricInner.adjointCocycle_lc` supplies the topological part of that construction over a number field. The proof here uses Baire category.

* `countable_geometricPoints` embeds the geometric points of an affine group of finite type into the functions from a finite set of coordinate generators to the countable algebraic closure.
* `isClosed_twistDiscrepancy` fixes a conjugator $x$. For each geometric point $g$ the function $\sigma\mapsto\psi^{-1}(\sigma(\psi(\sigma^{-1}g)))$ is locally constant. Near a given $\sigma$ one first fixes the inner argument and then its image under the outer Galois action. Intersecting the closed fibers for all $g$ gives the closed set $D_x$ where $x$ realizes the discrepancy.
* The inner condition covers the profinite Galois group by the countably many $D_x$. Baire's theorem supplies an interior point $\rho$ in one of them. On this set the adjoint cocycle $c$ has the fixed value $p(x)$. For arbitrary $\sigma$, set $a=\rho\sigma^{-1}$. For $\tau$ near $\sigma$ one has $c(a\tau)=c(a\sigma)$. Cancelling $c(a)$ and the action of $a$ in the cocycle law proves $c(\tau)=c(\sigma)$.

For connected reductive target, `IsGeometricInner.representative` now constructs the ordinary input to `CoherentTwists` for any map $f:C\to G$ and projection $p\circ f:C\to G_{\mathrm{ad}}$. The geometric inner condition alone suffices for the conjugators. No continuity of a choice of them enters the argument.
