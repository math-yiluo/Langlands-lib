# Heights detected by characters on a common overgroup

This is a geometric input for the nonarchimedean reduction in AGIKMS v3, §§2.1–2.3. It compares the Iwasawa height in a same-Levi intertwining integral with the separating coordinate used for the weight product of §1.7 and Appendix A.6.

For two parabolics $Q,R$ with Levi $M$, `HeightExtension` asks that a function $f$ on $M$ come from a continuous homomorphism $\phi$ to the discrete group of integers on some closed subgroup $H$ containing both parabolics. Suppose also that each compact subset of either radical lies in a compact subgroup of that radical.

`HeightExtension.vanish` starts with $n=p k$ in the radical of $R$, where $p\in Q$ and $k\in K$. As $H$ contains $n$ and $p$, the factor $k$ lies in $H\cap K$, a compact subgroup by closedness. Every continuous integer character vanishes on compact subgroups, since its image there is finite and the integers are torsion free. Thus $\phi$ vanishes on $n$, on $k$, and hence on $p$. It also vanishes on the unipotent part of $p$, so $f$ vanishes on the Levi projection of $p$.

Write $w_i$ for the block characters and $A_i$ for the corresponding height components. `ExtendsCentral` asks for such extensions of $b A_j-c A_i$ whenever $b w_j-c w_i$ is central in the larger Levi. Taking $b=\alpha(w_i)$ and $c=\alpha(w_j)$ for a central coordinate $\alpha$ gives all the two-by-two minor identities between the height of $n$ and the coordinate vector. `ExtendsCentral.radicalHeight` uses `wallProjection.preserves` to conclude that the height annihilates the kernel of the normalized projection along any direction regular for $\alpha$.
