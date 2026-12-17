# Integrated operators for normalized split tests

Let $e:Y\simeq P\times M$ be a topological group isomorphism, with Haar measures $\alpha$ on $P$ and $\mu$ on $M$. For a continuous compactly supported test $k$ on $Y$ and an isometric representation $\pi$ of $M$ with continuous orbits, `kpTraceSplitOperator` is the bounded operator
\[
 v\longmapsto \int_M\left(\int_P c^{-1} k(e^{-1}(p,m))\,d\alpha(p)\right)\pi(m)v\,d\mu(m).
\]
The construction uses `kpTraceNormalizedSplit_test` for the support and continuity of the inner integral and `integratedIsometricAction` for boundedness. In Lean the inverse at zero is zero.

`kpTraceSplitOperator.full` expresses this action in terms of Haar measure $\eta$ on $Y$. The full integral of $k(y)\pi((e y)_2)v$ is scaled by $c^{-1}$ and the Haar scalar of $(e^{-1})_*(\alpha\times\mu)$ relative to $\eta$. This follows from `kpTraceSplitAverage_integral` applied to the scaled test.

`kpTraceInsertWord.split_integral` treats an ordered word of translations on $Y$, with no additional averaging over the centre of $M$. Suppose the letter operator $B_w$ is given by integrating $\pi((e(j_w(x)))_2)$ against the local weight $b_w(x)$. The integral after inserting $w_1,\ldots,w_d$ equals $B_{w_1}\cdots B_{w_d}$ applied to the original operator's value. The proof is by induction on lists. For the leading letter, `kpTraceInsert.split` passes the insertion through the split integral. The remaining test stays continuous and compactly supported by `kpTraceInsertWord.test` and `kpTraceNormalizedSplit_test`. Thus `kpTraceInsert.integral` turns the leading insertion into the leading operator. The empty word gives the original operator.
