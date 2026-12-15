# Lifting through a quotient using a central element

Let $Q$ be a Lie subalgebra of a finite-dimensional complex Lie algebra $L$ and let $p:W\to D$ be a surjective $Q$-map. Suppose $z\in Z(U(L))$ acts as the identity on an $L$-module $V$. Assume also that every linear map $F:U(L)\to W$ with $F(Au)=A F(u)$ for $A\in Q$ and $pF=0$ satisfies $F(z)=0$. Then each $Q$-map $f:V\to D$ has a unique $Q$-linear lift through $p$. This is `EnvelopingCentralLift.Statement`, proved by `centralLift`.

This algebraic lemma is derived from `pbwLeftCoinduction` for use when a desired coefficient is a quotient. The auxiliary `covariant_lift` first extends the covariance condition from generators to $U(Q)$. A basis of $Q$ followed by a basis of a complement gives complementary PBW monomials. Choose preimages through $p$ on those monomials and extend by left covariance. Uniqueness of the PBW extension gives the prescribed map after composition with $p$.

For each $x\in V$, lift $u\mapsto f(ux)$ this way to $F_x$. Two such lifts differ by a kernel-valued covariant map, so $g(x)=F_x(z)$ is independent of the choice. Adding or scaling lifts gives linearity. For $A\in Q$, a lift for $Ax$ is $u\mapsto F_x(uA)$. Commuting $z$ with $A$ and using covariance gives $g(Ax)=A g(x)$. Since $zx=x$, we have $pg=f$. Applying independence to the matrix coefficients of any other intertwining lift proves uniqueness.
