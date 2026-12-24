# Support outside the global Levi orbit

Arthur, *A stable trace formula III*, pp. 22–26, gives the splitting formulas (2.6)–(2.7), defines the two-place test space on p. 24 and uses it in the proof of Lemma 2.3. The definition on p. 24 tests containment **after localization**. The orbit in the proof is for the **global** Weyl group. This module separates the two conditions and retains a sum over the other global Levi subgroups.

Write $r(L)=\dim\mathfrak a_L^G$, modeled by `relativeRank`, and $S(L)=V_{\rm fin}(G,L)$, computed by `ParabolicTerms.places` for the indicated embedding on a component. For the given product $f$, `CuspidalFamily.possible` requires

* $r(M)\le r(L)$, and
* some $v\in S(L)$ such that at **every** $j\ne v$ where $f_j$ is $M$-cuspidal, $L_j$ contains a local conjugate of $M_j$.

The second condition includes all cuspidal places other than $v$, including any outside $S(L)$. Only the weighted factor can escape the constant term test. The condition is necessary for a nonzero summand under the hypotheses of `possible_of_ne`. If the rank drops, the lower comparison kills the weighted factor, or the ordinary factor at the unstable place in the principal case. Outside $S(L)$, `LocalComparison.omitted` applies the archimedean comparison or descent with a nonzero kernel. For any other cuspidal place, the specified linear factorization through the local constant term gives zero when containment fails.

Let $J(L)$ be the difference block $\sum_\gamma a^L(\gamma)(I^{\mathcal E}_L-I_L)(\gamma,f)$ or the stable block with all its auxiliary weights $\iota(L,L')$. With $\mathcal O=W_0^G M$ and $w_L=|W_0^L|/|W_0^G|$, the two theorems `sub_par_remainder` and `stablePar_remainder` express the respective parabolic forms as

$$
 |W(M)|^{-1}J(M) + \sum_{L\notin\mathcal O,\;L\text{ possible}} w_L J(L).
$$

`orbit_add_remainder` applies the orbit calculation to the function equal to $J$ on $\mathcal O$ and zero elsewhere. Each remaining block outside the indicated support vanishes by expanding the weighted distribution **at each argument**, before summation. The difference formula uses the original `FiniteAt` for subtraction and the coefficient identity from the smaller global expansion. Neither proof exchanges a basis sum with a place sum. The root spaces, Weyl orders, constancy on the orbit, splitting, factorizations, relative height surjectivity and comparison inputs are hypotheses.

`remainder_zero` applies once the support condition fails for each off-orbit Levi. `not_possible_of_exclusion` permits a different excluding cuspidal place for each pair $(L,v)$. `not_possible_of_two` gives a sufficient condition using two cuspidal places at which local containment off the orbit implies lower global rank. `detects_of_local_rank` deduces this implication from rank preservation for $M$, rank nondecrease for each $L$ and a strict local rank inequality for such containments. These lemmas do not infer global containment from local containment or establish vanishing of the remainder on the entire two-place space.
