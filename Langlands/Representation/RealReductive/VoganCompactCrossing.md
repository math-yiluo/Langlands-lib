# The new compact line at a crossing

`VoganCartan.compactRootSum S` intersects the sum of the weight spaces in $S$ with the complexified compact Lie algebra. Independence of the weight spaces gives the intersection formula `rootSum_inter`. A compact vector is fixed by the Cartan involution, so it lies both in the sum for $S$ and the sum for $\theta S$. Thus only weights present together with their theta partners contribute to this intersection.

For a chamber $S$ suppose $\alpha\in S$ and $-\theta\alpha\in S\setminus\{\alpha\}$. The latter condition holds at the crossings from `splitFirst` to `compactFirst` by `neg_theta_mem_shared`. Since $\theta\alpha$ is absent, removing $\alpha$ leaves the compact part unchanged. For any nonzero $F$ of weight $-\alpha$, the vector $\theta F$ lies in the shared sum. Thus adjoining the negative root space adds the same line modulo that sum as adjoining $F+\theta F$. This vector is compact. The modular law gives the corresponding sum in the compact part. The new vector lies outside the old root sum by independence.

`compactRootSum_cross` records this description and `compactRootSum_finrank_cross` deduces that the complex dimension increases by one. This internal computation matches the change in the compact degree to the single crossing of positive systems.
