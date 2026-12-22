# Detecting neutrality in a permutation torus

`PermutationWeilDetectionStatement` is the cohomological vanishing argument in Arthur, *A stable trace formula III*, §8, proof of Lemma 8.2, pp. 126–127. For the maximal torus of a general linear group, the dual coordinates are permuted by the Galois group. The statement takes this action as input and allows arbitrary products. It treats the Weil cocycles before application of Langlands duality for tori or passage to a Levi subset.

Let $E$ be a number field, $\Omega/E$ a field extension and $W$ the projective limit for a transitive system of Weil maps over $E$ with surjective projections. Choose any one local-to-global Weil map $\theta_v$ for each finite place of $E$, with the compatibility and geometric reciprocity convention of `WeilMapSystem.IsLocalWeilMap`. Let $K/E$ be a finite Galois layer in $\Omega$ and let the action on $A$ factor through $\Gamma=\operatorname{Gal}(K/E)$. Fix a topological group isomorphism $e:A\simeq(\mathbf C^\times)^I$ with
$$
e(\sigma\cdot a)_i=e(a)_{\sigma^{-1}i}.
$$
For a continuous left cocycle $z:W\to A$, each of the following tests is equivalent to $[z]=1$.

* For all but finitely many places $v$ of prime absolute norm, there is $a_v\in A$ with $z(\theta_v(g))=a_v^{-1}(\theta_v(g)\cdot a_v)$ for all $g\in W_{E_v}$.
* For a fixed Galois extension $E/F$ of number fields, the same local condition holds above all completely split finite primes of $F$. One can omit arbitrary finite sets of places in both fields.

No normality of $K$ over $F$ is required. The degree-one test first forces inflation from $\Gamma$, then detects the neutral class on each coordinate stabilizer by the finite Chebotarev theorem. This gives the vanishing used on p. 127 with the permutation action retained throughout.
