# Grouping the diagonal fine traces by character

Fix a finite lift, a cut $L$ and centre data $H$. Let $K$ be the kernel of the global degree and let $z$ belong to the original Levi centre modulo the common neutral subgroup. The equivalence `twistEquiv` of `DiagonalFineTwists` identifies $z$ with a character $\lambda_z$ of $K$. The coefficient character `coarseCharacter` is the character of the inverse inducing point multiplied by $\lambda_z^{-1}$. It agrees with `classCharacter` on `fineRelations M`, since `mem_originalFine_range` identifies these twists with the annihilator of those relations.

The fibre `twistFibre` consists of fine indices $s$ of `H.traceRefinement L` with `twistCharacter` equal to $\lambda_z$. The refined and coarse coefficient characters agree on all of $K$ for such a pair. Write $n$ for the number of roots at $L$ and $n_s$ for the number in the node of $s$. For a table $f$ of fine traces, `twistSum` assigns to $z$ the sum

$$\sum_{s\in\mathrm{twistFibre}(z)} q^{d(n-n_s)} f(s).$$

`summedTraces` uses this function as the coarse table and keeps $f$ as its fine table. The decomposition in `LeviTraceExpansion` follows by reindexing through `traceData_atTwist_iff` from `DiagonalTraceRefinement`. This part is independent of any geometric interpretation of $f$.

On a labelled table with values in $K$, `coarseHitTrace` evaluates `faceHitTrace` at the coarse character with exponent $dn$. For labels supported on `fineRelations M`, the result equals the coefficient at `classCharacter`, by agreement on the invariants. Suppose the table has integral heights and measurable differences, the face realizes the chosen flat, and the finite coefficient for every twist equals the corresponding fine sum in general position. Then `summedTraces_originalCount` proves the ordinary count. Indeed the coefficient is constant there for each twist, so `faceHitTrace_count` gives $c q^{dn}/\#K$ times the measured value. The denominator equals the index in the trace identity by `traceData_originalCount_iff`. The comparison between the finite coefficient and the fine sum is an explicit hypothesis.
