# A valuation on Picard components and its values on the boundary

Let $R=K[[t]]$ and $F=K((t))$. In `ComponentValuationStatement` the maps $i:J\to G$ and $j:N\to H$ include the relative identity components. The given $f:G\to H$ is a generic isomorphism. Write $P_M(K)$ for the geometric Picard group of $M$.

## Restricting to the neutral models

`neutral_square` uses smooth base change to see that each residue fibre of $J$ is connected. Its image under $f\circ i$ contains the identity and lies in the identity component of the corresponding fibre of $H$. The range criterion for the relative identity component and the open immersion $j$ give a unique $g:J\to N$ with $j\circ g=f\circ i$. Connectedness of the generic fibres of $G,H$ makes $i,j$ generic isomorphisms. The square then shows that $g$ is a generic isomorphism too.

## Comparing the two kernels

Write $[x]$ for the class in $P_J(K)$ of a loop $x\in J(F)$, and $c$ for the component projection. `neronComponents` gives separate continuity of multiplication and identifies the identity component with the kernel of extension along $g$. By `componentProjection_ker`, `extendClass_ofLoop` and `picardLoop_ker`,

$$c([x])=1 \quad\Longleftrightarrow\quad g(x)\text{ comes from a section in }N(R).$$

The lemma `kernel_test` rewrites the right side in $H$. A section of $N$ maps to a section of $H$ with neutral reduction by `reductionComponent_ker`, and its loop is $f(i(x))$ by the square. Conversely, a section of $H$ with neutral reduction lifts to $N$ by the same kernel formula. If its loop is $f(i(x))$, injectivity of $j$ on loops forces the lifted loop to be $g(x)$. The assumed kernel criterion for $v$ therefore gives

$$c([x])=1 \quad\Longleftrightarrow\quad v(i(x))=1.$$

The first map is surjective by `picardLoop_surjective` and surjectivity of the component projection. The second is surjective because `neutralCosets` gives bijectivity of $i$ on loops and $v$ is surjective by hypothesis. The lemma `identify` applies the first isomorphism theorem to these two maps from $J(F)$ with equal kernels. It gives the unique isomorphism $e:\pi_0 P_J(K)\to\Lambda$ satisfying $e(c([x]))=v(i(x))$.

## The boundary image

Let $\delta$ be any boundary homomorphism satisfying the prescribed lifting formula. For $y\in G(R)$ choose $x\in J(F)$ with $i(x)=y|_F$. Writing $\bar y$ for the rational component of its reduction, the formula gives $\delta(\bar y)=[x]$, hence

$$e(c(\delta(\bar y)))=v(y|_F).$$

This puts every value on an integral section in the image. Conversely, `neutralCosets` gives surjectivity of reduction onto the rational component quotient, so every boundary value is obtained this way. Uniqueness of $e$ already follows from its formula on loop representatives.
