# Separating a subgroup by powers

`PowerSeparationStatement` isolates step (1) and the final pullback in
the non-archimedean proof of Mœglin–Waldspurger, volume I, III.2.2,
pp. 322–324. In that argument a torus is embedded in a product of
restrictions of scalars of the multiplicative group over a splitting
field. The formulation uses the resulting topological group properties.

Let $i:T\to D$ be a homomorphism of abelian topological groups that
is a topological embedding. Assume $D$ is locally profinite and a
compact subset generates it as an abstract group. Let $U$ be an open
subgroup of finite index in $T$. There is a positive integer $N$ such
that $d^N=i(t)$ implies $t\in U$. Consequently
$$
  i^{-1}(D^N i(U))=U.
$$
For any homomorphism $g:B\to D$ from an abelian group with image
$D^N i(U)$, the projection of the fibre product $T\times_D B$ to $T$
therefore has image exactly $U$.

The last assertion computes the image on rational points. The
construction of $g$ and the connectedness of its algebraic kernel
are separate parts of the torus argument.
