# A short exact sequence of scalar covariants

Let $A\subset B\subset L$ be complex Lie algebras, with $B=A\oplus\mathbb C y$ as vector spaces. A `VoganLieStep` records this decomposition using the coefficient $d$ of $y$, together with a character $\alpha$ of $B$ vanishing on $y$ and satisfying
\[
 d([x,z])=\alpha(x)d(z)-\alpha(z)d(x).
\]
In particular, $A$ acts on $B/A$ by $\alpha$. Linear forms such as $d$ and $\alpha$ are given on $L$ for convenience. The conditions only use their restrictions to $B$.

For an $L$-representation $V$, `lieCovariants` defines the space $C(A,\chi)$ of linear forms $f$ on $V$ with $f(xv)=\chi(x)f(v)$ for $x\in A$. Let $\chi$ be a character on $B$. Write $T=y-\chi(y)$ for the translated action on $V$. Precomposition with $T$ gives the last arrow in
\[
 0\longrightarrow C(B,\chi+\alpha)\longrightarrow C(A,\chi+\alpha)
 \longrightarrow C(A,\chi)\longrightarrow 0.
\]
`derivative` proves covariance by commuting $x$ past $T$. The kernel is exactly the extra covariance condition for $y$ (`kernel`). These assertions apply to arbitrary $V$.

For $L$ finite dimensional and $V$ free, `derivative_surjective` proves surjectivity. On sequences indexed by $n\geq0$ put
\[
 (xF)_n=(\chi(x)-n\alpha(x))F_n+d(x)F_{n+1}.
\]
The bracket identity gives a representation of $B$. For $f\in C(A,\chi)$, the map $v\mapsto (f(T^n v))_n$ intertwines the actions by induction on $n$. The shift taking a sequence to its tail is a surjective intertwiner from the action for $\chi+\alpha$ to this action. Projectivity under restriction (`VoganLieFree.lift_restriction`) gives a lift of the sequence map. Its zeroth coordinate is the desired preimage.

This is an internal construction for tracking character conditions one direction at a time in a free resolution. The motivation is the weight comparison for compact and noncompact directions in Vogan, *Representations of Real Reductive Lie Groups* (1981), §5.4, pp. 284–287.
