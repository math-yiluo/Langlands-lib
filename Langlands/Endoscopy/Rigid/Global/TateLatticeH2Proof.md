# Relative degree-two Tate duality for a lattice

`tateLatticeH2` proves [TateLatticeH2Statement](TateLatticeH2Statement.md), the surjectivity assertion from Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §3.1, (3.1) in degree two. The argument works with cochains and full idèles. Write $Q$ for the finite quotient, $E$ for the fixed splitting field, $X$ for the character lattice and $J$ for the idèles of $E$. Use additive notation after embedding $E^\times$ into $J$ by the diagonal map $\Delta$.

## Choosing the finite set

The diagonal map intertwines the given Galois action and the action on idèles. Thus $z=\Delta a$ is a two-cocycle of maps $X\to J$ by the stated identity for $a$. The proof uses no further consequence of normalization at $(1,1)$. Apply [enlarge](TateLatticeGluing.md) to $z$ to include the ramified places and the finitely many places where a value on a basis vector fails the unit condition. The resulting admissible index changes only the places. In particular the choice of places is independent of the simultaneous fundamental cocycle $c$.

## From local expressions to degree zero

Fix any such $c$ and write $c_w(q,r)$ for its idèle at $w$. [Assembly](TateLatticeAssembly.md) uses local Tate duality in the coordinates of the dual lattice and glues the primitives outside the chosen set. This first gives an equivariant family of weights of unrestricted degree and an idèle cochain. In the idèle class group the entries of $c$ coincide and $z$ vanishes. The [global calculation](TateLatticeGlobal.md) then supplies the cochain correction of [removeDegree](TateLatticeDegree.md). The result of `principal_expression` is
$$
z(q,r)(x)=\sum_w d_w(x)c_w(q,r)+qB(r)(q^{-1}x)-B(qr)(x)+B(q)(x),
$$
where $\sum_w d_w(x)=0$, $d_{qw}(qx)=d_w(x)$ and every $B(q)(x)$ is principal.

## Descent and ratios

For each $q$, `descend` chooses $t(q)(x)$ with $\Delta t(q)(x)=B(q)(x)$. Injectivity of $\Delta$ makes the lift multiplicative on the multiplicative copy of $X$. Package the additive forms $d_w$ into the homomorphism $d$ by taking their pointwise tuple. For every reference place $b$, `ratio_spec` gives
$$
\Delta\left(\prod_w \operatorname{ratio}(c(q,r),w,b)^{d_w(x)}\right)
 = \sum_w d_w(x)c_w(q,r) - \left(\sum_w d_w(x)\right)c_b(q,r).
$$
The last term vanishes by degree zero. Substitution in the cochain identity and injectivity of $\Delta$ now give the asserted multiplicative equation with the same $d$ and $t$ for every $b$.
