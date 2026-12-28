# Character fibres for the trivial datum

Let $K$ be the kernel of the global degree of a finite lift. At every eligible node of the coroot tower the original and endoscopic centres for the trivial datum coincide. Thus the twist group `NodeTwist` is the quotient of the fixed centre at $S$ by `neutral`. The first isomorphism theorem and `fineCenter_ker` identify this quotient with the image of `fineCenter` in the character group of $K$. The coefficient character `nodeCharacter` is the inverse of the corresponding character. By `mem_fineCenter_range` it is trivial on `fineRelations S`.

Given a table $f$ on nodes, `sharedTraces` uses $f$ evaluated on the initial elliptic parameters in `summedTraces`. At an eligible node $P$ the refinement from `FineStableReconstruction` attaches to each fine parameter $s$ a twist. Its character is `nodeIndexCharacter`. The fibre over the character of a central element $z$ consists precisely of those $s$ whose refined coset contains $zu$ for some $u$ in `neutral`. Indeed, `nodeTwistEquiv` is injective, and the translate in `twist_eq_iff` starts at the identity for this datum.

Writing $P_s$ for the child at the underlying elliptic parameter, `nodeTwistSum` sums $q^{d(|P|-|P_s|)} f(P_s)$ over this fibre. `nodeSums` uses this coarse table on eligible nodes and zero elsewhere. Reindexing by the coset description proves `nodeSums_decomposition`. Finally `nodeSums_ordinary_iff` expresses the ordinary count with a prescribed table $J$ as the equality of each eligible sum to

$$\frac{c\,q^{d|P|}}{|K|}\,J(P).$$

This last equivalence uses `neutral_index` to identify the relative index of centres. It leaves the evaluation of the character sums as a hypothesis.
