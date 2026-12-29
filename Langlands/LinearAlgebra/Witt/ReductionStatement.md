# Witt reduction and additive inverses

`Langlands.Witt.WittReduction` states Lemma A.1.1 and the quadratic additive inverse formula directly preceding it in Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.1, p. 73. The field has characteristic different from two, expressed by invertibility of two. No nonsingularity hypothesis is imposed on the quadratic form $q$ on the finite-dimensional space $V$.

Write $b_q(x,y)=q(x+y)-q(x)-q(y)$. The hypothesis $W\subseteq W^\perp$ is isotropy for $b_q$. Inside $U=W^\perp$, the copy of $W$ is the inverse image `S` of $W$ by the inclusion $U\to V$. Isotropy ensures this is all of $W$. The first conjunct asks for a quadratic form $r$ on the actual quotient $U/S$ whose pullback by the quotient map is the restriction of $q$ and whose class equals that of $q$. The pullback equation determines $r$ uniquely by surjectivity. Both classes use `classOf`, so the induced form may still have radical.

The second conjunct states $[-q]=-[q]$ in the additive group `QW`. This file states the two assertions without proving them.
