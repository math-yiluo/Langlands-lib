# Trace of a sum of shifted Tate twists

This calculation isolates the shift and twist in the passage to Frobenius traces in the proof of Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, Theorems 15.17 and 15.18. It is a general identity for Weil complexes on a scheme locally of finite type over a finite field $k$ with $\ell$ invertible in $k$.

For a finite family $K_i$ and natural numbers $r_i$, `twistedSum` forms the iterated biproduct of $K_i(-r_i)[-2r_i]$ in the order supplied by the finite enumeration. At a point $y$ over the chosen degree-$n$ extension the trace is
$$\sum_i (|k|^n)^{r_i}\operatorname{Tr}_y(K_i).$$
This includes the empty sum and counts each index once even if the associated complexes agree.

`trace_term` uses the shift identity for Weil complexes. Its sign is positive since $-2r$ is even. Multiplicativity under tensoring by a lisse sheaf reduces the twist to the trace of the Tate sheaf. The isomorphism `WeilSheaf.tateTwistSheafIso` presents that sheaf as a constant twist, with Frobenius scalar $|k|^r$ by the cyclotomic unit identity. The constant sheaf has trace one, giving the stated factor over the extension.

`trace_sumList` obtains the trace of the zero object from a contractible triangle and uses the distinguished triangle of a binary biproduct at every induction step. Applying this to the enumeration of the finite type gives `trace_twistedSum`.
