# Proof of stability and lifting for the ordinary germ

`stableGermLaws` proves the test-space lemma of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.2, pp. 261–262, in the formulation `StableGermLaws` of the module `StableGermStatement`. The separation argument below uses annihilators and the double annihilator identity in place of the invertible matrix of stable evaluations used in the source. The helper lemmas `geometricAt_regularNear`, `mem_nearClasses` and `regularSpan_supportedOn` come from the module `GermsProof`.

Write $K$ for the common kernel of the stable rows, $N$ for the tests vanishing locally at $C$, and $q$ for projection to the local quotient. The ordinary germ representative $g$ takes values in $N^\perp$, which equals the subspace supported on $C$ by `geometricAt_regularNear`.

## Preservation of stability

Choose a basis of $q(K)$ and lift its vectors to tests in $K$. Since this basis is finite, there is a single neighborhood on which the defining identity $g(\delta)(f)=\delta(f)$ holds for all the lifts. A stable $\delta$ kills all of them. The functional on the local quotient induced by $g(\delta)$ therefore vanishes on $q(K)$, so $g(\delta)$ kills $K$. This is `eventually_stable_germ`. Since $g(\delta)$ is also supported on $C$, the first assertion of the statement follows on the same neighborhood.

## Lifting a stable distribution

Shrink the prescribed support neighborhood to a row-saturated neighborhood $W$ using `StableCutoffs`. Let $H$ be the span of stable rows indexed in $p^{-1}(W)\cap V$ and $M=g(H)$. The support of each row shows that $H$ lies in the regular span over $V$ and meets the required proximity condition. Every row annihilates $K$.

Let $f$ annihilate $M$. Saturation shows that the stable rows tend to the class filter on distributions as their indices approach $C$. Thus on a smaller neighborhood, evaluation of $f$ on each row agrees with evaluation on its image under $g$. In particular the stable evaluations of $f$ vanish there on $V$. Continuity of $p$ makes the preimage of an open neighborhood of $C$ open in the index space; density of $V$ and closedness of the zero set of the continuous stable evaluation extend this vanishing to every index in that preimage. This proves the detection step of `stable_rows_detect`. Openness of $V$ is not used.

By `localize_stable_kernel` one can now cut $f$ down to a test $f'$ agreeing with $f$ near $C$ and having zero regular evaluations outside the cutoff. Each row is wholly inside or wholly outside, so $f'\in K$ and $f'-f\in N$. A stable $\tau$ supported on $C$ kills both of these subspaces and therefore kills $f$. Since $M$ is a subspace of the finite-dimensional local dual, the double annihilator identity gives $\tau\in M$. Taking a preimage in $H$ proves the lifting assertion.
