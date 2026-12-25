# Invariance under the source automorphism group

`weightedActionLaws` proves `WeightedActionLaws`, the change of variables and the linear vanishing argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.13, pp. 232–233. Write $I$ for `endoscopicWeighted E m S` restricted to the allowed subspace $U$.

**Invariance.** Fix $x$, a distribution $\delta\in U$ and a test $f$, and let $\sigma$ be the permutation of the parameters given by the hypothesis for $x$. Both $I(\rho(x)\delta)(f)$ and $I(\delta)(f)$ are finite sums over the parameters, and `Fintype.sum_equiv` matches the term indexed by $i$ for $\delta$ with the term indexed by $\sigma(i)$ for $\rho(x)\delta$. Each term is a coefficient times the stable evaluation of the transferred test.

The coefficient `endoscopicFactor` depends only on the triple formed by the ambient dual realization, the cocycle and the endoscopic datum. By hypothesis the triple at $\sigma(i)$ equals the triple at $i$ with its datum replaced by an equivalent datum $D'$. After this substitution, the second part of `endoscopicConjugacyLaws` (equivalence preserves ellipticity and the center index, hence the factor at every source index $m$) identifies the two coefficients. By hypothesis the transfer of $f$ at $\sigma(i)$ is the image under the given isomorphism $e$ of the transfer of $f$ at $i$, and the stable integrals intertwine $e$ with the action on $\delta$. Hence the two remaining factors agree. This proves $I(\rho(x)\delta)=I(\delta)$ on every test.

**Normalized combinations.** By linearity, $I\bigl(\sum_{x\in s}c_x\,\rho(x)\delta\bigr)=\bigl(\sum_{x\in s}c_x\bigr)I(\delta)=I(\delta)$ when the coefficients sum to one. If the combination is zero, the left side is $I(0)=0$, so $I(\delta)=0$.

**Vanishing on differences.** Each difference $\rho(x)\delta-\delta$ lies in the kernel of $I$ by invariance, so the kernel contains their span (`Submodule.span_le`).
