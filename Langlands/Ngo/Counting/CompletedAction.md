# Rational translates in the completed unramified action

`Langlands.Ngo.Counting.CompletedActionStatement` concerns an affine group scheme $G$ of finite type over a nonarchimedean local field $F$ acting on a separated $F$-scheme $Z$. Fix two $F$-points $x,y$ of $Z$. Write $K=F^{\rm sep}$, $I$ for inertia and $L$ for the completion of the maximal unramified extension. Use any homomorphism $i:G(K)^I\to G(L)$ given by extending points through $K^I$ as in `IsCompletedPointMap`.

* For $u\in G(K)^I$, the equality $ux=y$ over $K$ holds if and only if $i(u)x=y$ over $L$.
* Suppose $t:T\simeq G_x$ identifies a torus with the scheme stabilizer of $x$. For every corresponding completion map $j$ on $T$ and $a\in T(K)^I$, the equality $u=t(a)$ in $G(K)$ is equivalent to $i(u)=t(j(a))$ in $G(L)$. Here the stabilizer is included in the ambient group and the coefficient identifications are understood.
* With the same torus hypothesis, a transporter from $x$ to $y$ exists over $K$ if and only if one exists in $G(L)$ fixed by some positive power of the completed action of a chosen lift of geometric Frobenius. The period can depend on the transporter.

This is an internal comparison for passing from the rational orbit description in Ngô §1.7 to the Frobenius description used in §§8.2.4–5. The last assertion allows a change of transporter by a stabilizer point before extending to the completion. It does not require all completed points to have finite Frobenius orbit.
