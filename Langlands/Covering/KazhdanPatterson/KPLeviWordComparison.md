# Finite combinations of proper Levi word traces

`KPLeviParameter` is the support condition of `KPBlockWordExpansion` on one unramified family. The family either has a proper isobaric product or factors almost everywhere into at least two systems belonging to the specified lower-rank family.

`KPLeviTraceTerm` describes a function of spherical Hecke words as the trace against $IT$ for a bounded operator $I$ and a trace-class operator $T$ on a Hilbert space. The range of $IT$ lies in the closed span of an orthogonal family of spherical eigenspaces. A nonzero compression of $IT$ to one of these subspaces requires `KPLeviParameter` for the corresponding Satake parameters. The bounded factor allows an intertwiner. `KPLeviTraceTerm.expansion` uses the trace ideal property and `kpLeviWordTrace_expansion` to deduce a convergent block expansion.

For `KPGenuineBlockIdentity.of_levi`, write $T$ for the genuine discrete word trace and $L$ for the ordinary cuspidal word trace. Given a scaled identity on all words

$$T+\sum_i b_iG_i=a\left(L+\sum_j d_jH_j\right),$$

the conclusion concerns $aL-T$. The outer sums are finite. On the covering side each $G_i$ satisfies `KPLeviTraceTerm` for `KPGenuineBlockSystem`. Each $H_j$ on the linear side needs a block expansion. This follows in particular from an ordinary proper expansion by `KPBlockWordExpansion.of_proper`, or from the trace calculation above. The equality of total traces and the indicated spectral inputs remain hypotheses.

The proof adapts the sum-type argument of `KPProperWordExpansion` to `KPBlockWordExpansion`. Addition uses disjoint indexing and the maximum of the two bounds for each letter. Scalar multiplication restricts the support and scales the sum. Induction on the finite outer sets and subtraction give the result, with the ordinary corrections entering with coefficient $-a$.
