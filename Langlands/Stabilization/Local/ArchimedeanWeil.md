# Archimedean localization of two-term Weil cohomology

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
X.9, p. 1253, lift a class $\delta_0$ to a global class $\delta$ by extending
the character on the kernel of a relative Weil group. `Statement` gives a
derived version of this step for both archimedean cases.

Fix a global Weil map system over $F$ and a finite Galois layer $E/F$.
At a complex embedding take $[E:F]=1$. At a real embedding take $E/F$
quadratic and assume that every extending embedding is nonreal. Given a
local Weil map $j$ at this embedding, `Splits` asserts the existence of a
continuous homomorphism $r$ from the absolute global Weil group to the
local Weil group satisfying
$$
rj=1_{W_v}, \qquad qjr=q,
$$
where $q$ is projection to $\operatorname{Gal}(E/F)$. It also asserts that
localization is surjective on `WeilLocalization.H10` for every two-term
complex with action through this group. Continuity is imposed on the first
component of a cocycle pair, as in `WeilLocalization.Cocycle`.

The retraction formulation comes from extending the identity character on
the complex kernel using `ArchimedeanRetraction`. The projection condition
allows the same retraction to lift pairs for all such complexes. The
statement assumes the local map and the splitting layer and stops at
cohomology, before passage to an automorphic character.
