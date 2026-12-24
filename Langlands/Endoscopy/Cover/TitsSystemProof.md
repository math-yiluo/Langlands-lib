# The Tits system and its transitions

`Langlands.Endoscopy.Cover.titsSystem` proves `TitsSystemStatement`, the realization of Kaletha's gauge presentations of the L-group in *On L-embeddings and double covers of tori over local fields* (2026), §3.3, Definitions 3.3.2 and 3.3.3 and Remark 3.3.4, p. 1242. It applies to any finite signed set with equivariant character labels and locally constant permutation action as in `CoverDatum`. The construction uses `Cover.SignedGaugeProducts` for the algebra of the signs.

A numbering of the signed set supplies a gauge. For any gauge $p$, `CoverDatum.titsSystem` realizes the specified products $t_p(s,t)$ as normalized cocycles with discrete coefficients. The permutations for $s^{-1}$ and $(st)^{-1}$ are locally constant by continuity of multiplication and inversion, so the index set of the product is locally constant. Setting either input equal to one gives an empty index set because the middle sign would have to agree with one of its neighbors. Evaluating `analyticTits_cocycle` on every cocharacter gives the required inhomogeneous cocycle equation with the contragredient action.

For an arbitrary realization $P$, its evaluation identity determines `lCocycle` in the analytic dual. Each value is its own inverse by `signProduct_inv`, so $P$ has cocycles of order dividing two. For gauges $p,q$, the cochain $b_{pq}$ in `gaugeChange` is locally constant by the same permutation argument. The identity

$$t_p(s,t)b_{pq}(st)=b_{pq}(s)\,(s\cdot b_{pq}(t))\,t_q(s,t)$$

from `gaugeChange_differential` gives multiplicativity of $(z,s)\mapsto(zb_{pq}(s),s)$ for the two twisted group laws. Its inverse divides by $b_{pq}(s)$, and both maps are continuous in product coordinates. For $p=q$ both sign conditions in the cochain are impossible, giving the identity transition.

Finally `gaugeChange_mul` gives a single dual point $A$ for $p,q,r$ with

$$b_{pq}(s)b_{qr}(s)=A\,b_{pr}(s)\,(s\cdot A^{-1}).$$

Normalization reduces conjugation by $(A,1)$ in the target extension to multiplication of the first coordinate by $A\,(s\cdot A^{-1})$. Thus composing two transitions agrees with the direct transition up to the stated dual conjugation.
