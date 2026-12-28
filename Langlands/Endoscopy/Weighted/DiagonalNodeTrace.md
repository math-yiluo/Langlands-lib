# The finite coefficient on an induced diagonal row

Fix an ambient Levi $N$ and a node $P$ admitted there. Use the row $I$ of the product of the retained block with the auxiliary branch blocks, with its own invariant frame. Let $K$ be the kernel of the global degree of the finite lift and let $q$ be the cardinality of the constant field. For a scalar $a$, exponent parameter $d$ and truncation parameter $\eta$ in this row, `nodeCoefficient` is `faceTotal` at the top Levi of $I$ and the empty face, with scalar $a$ and power $q^{d|P|}$, divided by $|K|$.

The product has unit labels by `nodeProducts` of `InducedCellLabels`. Let $i$ be any map from the product classes `I.wholeBlock.block.C` to $K$. All chamber cells over a class $c$ share the invariant $i(c)$. For every such map, `unitFaceTrace_total` gives the coefficient as the hit trace evaluated at the trivial character. If $i(c)$ belongs to `fineRelations S` for every class $c$, the same formula holds at `nodeCharacter` of any twist. Indeed this character is trivial there by `nodeCharacter_eq`, so `faceHitTrace_eq` preserves the sum.

Suppose $a\ne 0$ and a common table on nodes is given. Assume at each eligible $P$ that the coefficient in general position agrees with `nodeTwistSum` for every twist. The integral heights and measurable differences of the product allow `topTotal_count` to evaluate this constant as

$$\frac{a\,q^{d|P|}}{|K|}\,I.\mathrm{wholeBlock}.\mathrm{value}(\top).$$

The whole-place identity `values_whole` transports this value to the node table of any place partition. This proves the ordinary identity by `nodeSums_ordinary_iff`. The decomposition in `nodeTrace` follows from `nodeSums_decomposition` independently of the coefficient comparison.
