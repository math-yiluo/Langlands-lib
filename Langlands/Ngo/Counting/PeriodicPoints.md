# Frobenius-periodic points of affine groups

`Langlands.Ngo.Counting.PeriodicPointsStatement` supplies the point comparison used to describe unramified classes in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5, printed pp. 143–145. It applies to any affine group scheme $G/F$, including a torus or an ambient reductive group.

Let $K/F$ be Galois with normal subgroup $I$, let $U=K^I$, and take a Frobenius lift satisfying `IsFrobeniusLift`. Suppose $j:U\to E$ is an $F$-embedding intertwining the lift with $\sigma\in\operatorname{Aut}_F(E)$, and suppose every $\sigma$-fixed scalar belongs to the image of $j$.

There is a unique homomorphism $J:G(K)^I\to G(E)$ with the following properties. Each $a$ and $J(a)$ arise from a common $U$-point by the inclusion and $j$ respectively. The homomorphism is injective and its image contains all points fixed by any positive power of $\sigma$. It intertwines each automorphism of $G(K)^I$ inducing the chosen lift on underlying points with the coefficient action of $\sigma$ on $G(E)$. In the intended application $E$ is the completion of the maximal unramified field. The hypothesis on fixed scalars is separate from this point comparison.
