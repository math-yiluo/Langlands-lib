# Vanishing for permutation coordinates

`permutationWeilDetection` proves `PermutationWeilDetectionStatement`. It gives the vanishing in the last paragraph of Arthur, *A stable trace formula III*, §8, p. 127, by a stabilizer test on the given coordinates.

## Restriction of a global witness

If $[z]=1$, there is $a\in A$ with $z(x)=a^{-1}(x\cdot a)$ for every $x\in W$. Restricting along $\theta_v$ gives local neutrality at every finite place $v$ with the same witness. This proves the converse implications of both parts.

## Descent and finite detection

Suppose that the restrictions of $z$ are neutral at all degree-one places of $E$ outside a finite set $B$. A place of $K$ of prime absolute norm lies above a place of $E$ of prime absolute norm (`degree_one_below`). Indeed its norm is a power of the norm of the place below, with exponent the residue degree. By `RelativeWeilInflation.split_test` for $K/E$, all but finitely many such places of $K$ lie above places outside $B$. Thus the degree-one part of `absoluteWeilInflation` gives a cocycle $d$ of $\Gamma=\operatorname{Gal}(K/E)$ with $d\circ\pi=z$ and $[d]=1\iff[z]=1$.

Let $R\subseteq\Gamma$ be the union of the images $\pi(\theta_v(W_{E_v}))$ over the places $v\notin B$ of prime absolute norm. The private lemma `hits` shows that $R$ meets every conjugacy class of $\Gamma$. Let $\sigma\in\Gamma$. `chebotarevDegreeOne` gives a place $v\notin B$ of $E$ of prime absolute norm and a place $w\mid v$ of $K$, unramified, at which $\sigma$ is an arithmetic Frobenius. In particular $\sigma$ stabilizes $w$. By `AbsoluteWeilInflation.local_at` there is $x\in W_{K/E}$ such that $g\mapsto x\,p_K(\theta_v(g))\,x^{-1}$ is a local-to-relative map for $w$. Its image in $\Gamma$ is the decomposition group of $w$, by `range_projection_comp_eq`. This group is the stabilizer of $w$, by `mem_range_decompositionHom_iff_mem_stabilizer`. So $\sigma$ is the image of some $x\,p_K(\theta_v(g))\,x^{-1}$. Hence $\pi(\theta_v(g))=t\sigma t^{-1}$ with $t$ the inverse of the image of $x$ in $\Gamma$.

For $\gamma=\pi(\theta_v(g))\in R$, local neutrality at $v$ gives $d(\gamma)=z(\theta_v(g))=a^{-1}(\gamma\cdot a)$ for some $a\in A$, which may depend on $v$. Apply both implications of the permutation part of `frobeniusDetection` to $d$ and $R$. First, the coordinates of $d(\gamma)$ fixed by $\gamma$ are trivial for every $\gamma\in R$. Since $R$ meets every conjugacy class, this then proves $[d]=1$. Hence $[z]=1$.

## Places over split primes

Let $E/F$ be Galois, $V$ a finite set of finite places of $F$ and $B$ a finite set of finite places of $E$. `RelativeWeilInflation.split_test` for $E/F$ shows that all but finitely many places of $E$ of prime absolute norm lie above completely split places of $F$ outside $V$. Removing the finitely many places in $B$ leaves a cofinite set of the places of $E$. Hence local neutrality at the places named in the second part implies the hypothesis of the first part, and $[z]=1$ follows.

## Role of the conventions

*Geometric reciprocity.* `chebotarevDegreeOne` realizes $\sigma$ as an arithmetic Frobenius, while the local maps follow the geometric convention. The proof uses only that $\sigma$ stabilizes $w$, hence lies in the decomposition group, which is the whole image of the local map. It never identifies the image of a particular element of $W_{E_v}$ with $\sigma$ or $\sigma^{-1}$. So the two conventions need not be compared. In the descent step the geometric convention acts only inside `absoluteWeilInflation`.

*Finite Galois actions.* The action of $W$ on $A$ factors through $\Gamma$. The topological isomorphism $e:A\simeq(\mathbf C^\times)^I$ intertwines the action of $\Gamma$ with the permutation action on coordinates, $e(\sigma\cdot a)_i=e(a)_{\sigma^{-1}i}$. This is exactly the hypothesis of the permutation part of `frobeniusDetection`, which is applied to the underlying multiplicative isomorphism of $e$. The descent step uses $e$ only as a topological isomorphism. The finite test is applied in $\Gamma=\operatorname{Gal}(K/E)$. The extension $E/F$ enters only through `split_test`, and no normality of $K$ over $F$ is used.
