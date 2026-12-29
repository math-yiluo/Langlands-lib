# Transport of the split component in a rational frame

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2, pp. 149–150, takes a centralizer of the invariant central directions. In §5.3, p. 151, the torus comparison runs from the connected fixed torus through the quotient to the endoscopic torus, and the Lie parameter uses its inverse. This module constructs the corresponding split direction on the frame tori. Identification with the standard dual Levi after a choice of chamber is a separate root datum comparison.

Write $z:A\to U$ for the split component of the endoscopic connected centralizer in the frame torus. Let $q:W\to U$ be the fixed-to-quotient isogeny, $r:U\to W$ the norm lift and $n$ the period. In ordinary function order the defining identities are $qr=[n]_U$ and $rq=[n]_W$.

`exists_direction` takes the closed split torus image $a:T\to W$ of $rz$. Its factor $l:A\to T$ is schematically dominant. Since $qal=z[n]_A$, the map $qa$ factors through $z$, giving `project` $f:T\to A$. Cancellation gives $fl=[n]_A$. Multiplication by a positive integer on a torus is surjective, so $f$ is surjective. The composite $zf=qa$ is finite, hence $f$ is finite. Flatness follows from surjectivity for a homomorphism of tori. This gives the isogeny and the commutative square of `Direction`.

For any embedding into a separated ambient group, `centralizer` identifies the centralizer of the closed split torus with that of the norm parametrization on all test schemes. This follows by schematic dominance of $l$.

`project_bijective` proves injectivity of $df$ by the square, injectivity of $da$ and invertibility of $dq$. The two smooth isogenous tori have equal Lie dimension. Thus `inverse` is defined on all of $\operatorname{Lie}(A)(F)$ and satisfies

$$da\circ(df)^{-1} = (dq)^{-1}\circ dz,\qquad n(df)^{-1}=dl.$$

These are `inverse_image` and `period_inverse`. They fix both the direction and the normalization on the split summand.
