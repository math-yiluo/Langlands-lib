# Short and doubled roots of a unitary triple

`Triple.shortRoot` is the real part of the diagonal entry at the first index $i$ of an ordered triple $(i,j,i^*)$. It is a real linear functional on the split part of a parabolic pair in the unitary group. The calculation uses the diagonal realization `RootModel` and the signed corner logarithm `upper`.

For a unitary Lie matrix $X$, `mem_root_iff` tests the root equation of weight $\gamma$ on integral split cocharacters $y$. For every nonzero entry $X_{kl}$ the test is

$$\gamma(H_y)=y_k-y_l.$$

Indeed $H_y$ is diagonal, so cancellation of the entry gives the test. Conversely, the tests imply the commutator identity at each $H_y$ entry by entry. `RootModel.SplitShape` gives the span needed to extend the identity to the split part by real linearity.

For the unitary Galois action, $y_j=0$ and $y_{i^*}=-y_i$. The support of `upper (z,0)` therefore puts it in the root space of `shortRoot`, while `upper (0,t)` belongs to the space for twice that functional. If the level is injective, $e_i-e_{i^*}$ is an allowed test and evaluates the short functional to one. Nonzero coordinates exhibit nonzero vectors for both roots. Adding the two vectors places `upper (z,t)` in the ray space of `shortRoot`.

For a standard level with these properties, `shortRoot_ray` identifies this direction with that of the root read from the restricted coordinate weight at $i$. One of $i,i^*$ is below the fixed index. Its positive weight and the reversal identity give the required signed weight. `ReadsRoots.root_spec` supplies a positive factor on the spanning cocharacters, so the two covectors have identical normalized rays.
