# Inner twists of pairs with a marked maximal torus

Arthur, *A stable trace formula III*, §7, pp. 97–98 and 100–101, uses an inner class for the **pair** and compares the isomorphisms in (7.4) up to conjugation in the reference Levi. `TorusLeviInnerStatement` is a derived compatibility result for this step in coordinates that match the torus.

Let $K$ be an algebraic closure of a characteristic-zero field $F$. Fix an adjoint quotient $q:G\to A$ and a chain $T\xrightarrow{i}M\xrightarrow{m}G$ over $F$ with maximal torus composite and $m$ monic on underlying schemes over $F$. Write $u=i$ and $v=q\circ m\circ i$ on $K$-points. For a chain $T\to N\to H$ over $F$, take isomorphisms $e:H_K\to G_K$ and $c:N_K\to M_K$ commuting with the arrows and acting by the identity on the marked $T_K$. Here and below we use the same letters for the induced maps on $K$-points.

* If $e$ exhibits an adjoint twist by $a$, then for each Galois element $\sigma$ there is $x\in T(K)$ with $v(x)=a_\sigma$ and
  $$c(\sigma y)=u(x)\,\sigma(c(y))\,u(x)^{-1} \quad (y\in N(K)).$$
* Take a second chain $T\to L\to J$ with such coordinates $e',c'$, and an isomorphism $(f,g):(H,N)\to(J,L)$ over $F$ matching the arrows and the fixed torus. If $e'f$ differs from $e$ by the inner action of $z\in A(K)$, then there is $x\in T(K)$ with $v(x)=z$ and
  $$c'(g(y))=u(x)\,c(y)\,u(x)^{-1} \quad (y\in N(K)).$$

In both cases the comparison fixes the image of the torus pointwise. The maximal torus centralizer property supplies the lift into $T(K)$, and monicity allows restriction to $M$. This applies to Levi embeddings and requires no parabolic hypothesis. It asserts individual lifts of adjoint elements without requiring the lifts to form a torus cocycle.
