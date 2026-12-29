# The ordinary torus in the ambient group

Fix an ordinary chart with centralizer $j:T\to M$ of the chosen base vector $x$ in the Levi, and let $i:M\to G$ be the given inclusion. The homomorphism `ambient` is $i\circ j$. It represents the full centralizer of $di(x)$ in $G$ and is a maximal torus.

Indeed, on affine refinements of every test scheme, compatibility of the differential with conjugation takes the stabilizer equation in $M$ to the one in $G$. Conversely, `ambientBase_centralizer` shows that every ambient centralizer element factors through the Levi. The monomorphism $i$ reflects the stabilizer equation there, so the element factors through $j$. This proves equality of subgroup functors. Uniqueness of a representing object identifies the composite with the maximal torus provided by regularity.

For a Levi class $c$, write $p$ for the chosen geometric Levi transporter. If a $T$-valued cocycle maps under $i\circ j$ to $i(p)^{-1}\sigma(i(p))$ for each Galois automorphism $\sigma$, `cocycle_eq` identifies it with the original ordinary transporter cocycle. The image of the latter under $j$ is $p^{-1}\sigma(p)$, and $i$ commutes with the coefficient action. Cancellation through the composite gives pointwise equality before taking cohomology classes.
