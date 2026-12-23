# Global rational components on the invariant basis

Let $q:G\to Q$ be a global central extension, $s$ a lift in one component of $G(F)$, and $d$ a local descendant for $q(s)_S$. Assume conjugation compatibility of its invariant unipotent basis at the chosen tuple of components. `rationalAction` acts on these labels by the global rational components $D$ of the centralizer of $q(s)$ through the diagonal and the local action. In particular it preserves each local orbit.

`Carries` says that the conjugation of tests by the localization of a rational $g$ carries one label to another. `carries_iff` uses the projected component of $g$ to recover this condition from `rationalAction`. Indeed the localization comparison supplies a local lift and its underlying tuple determines it uniquely. The action on its projection is given by pullback of tests. `Translated` also requires $g^{-1}sg=i(z)s$ for the specified central translation. Projecting this equation gives the required centralizer point, so `translated_iff` identifies the condition with `CentralQuotient.TransportsLabel`.

The two stabilizers in Arthur, *A stable trace formula I. Local and global expansions*, §2, (2.4) and (2.6), have counterparts here. `liftStabilizer` is the subgroup of the rational components $C$ of the centralizer of $s$ fixing the given label. `mem_liftStabilizer` tests membership by the action on tests of a representative. `unitStabilizer` is the set of central units preserving the pair. `SameUnitOrbit` relates labels through these translations and rational conjugation.

Assume the rational component sequence `RationalComponentRatioStatement`, boundedness of $s$ outside $S$, inclusion of all infinite places in $S$ and hyperspecial levels away from $S$. The comparisons for bounded lifts identify `SameUnitOrbit` with the orbit relation for $D$ and `unitStabilizer` with the commutator image of the stabilizer in $D$. Hence `unitOrbit_sum` gives the regrouping used in *A stable trace formula II. Global descent formulas*, (1.4). For a finite family of inequivalent representatives $a_j$ in the local orbit $O$, covering the support in $O$ of a function $f$ constant on their global orbits, it gives
$$
 \sum_j |Z_{S,o}(s,a_j)|^{-1}|C_{a_j}|^{-1} f(a_j)
   = |D|^{-1}\sum_{b\in O}f(b).
$$
Here $Z_{S,o}(s,a_j)$ denotes `unitStabilizer`. The proof applies the disjoint orbit calculation of `ComponentMultiplicity`. To apply the result to arithmetic classes one must still relate the test action to unipotent conjugacy, supply representatives and verify the coefficient conditions.
