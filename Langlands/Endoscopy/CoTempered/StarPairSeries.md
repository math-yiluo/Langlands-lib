# Endpoint contributions for a segment and its deletions

Write $S_j=D.\mathrm{seg}(\rho,j)$ for the GL factors and $F=J_{\rho,d}$ for the table derivative. `EndSeries` describes the following composition series at GL rank $\operatorname{rank}(\rho)$. The operator $A$ records constituents of normalized induction by a fixed irreducible GL representation of rank $\operatorname{rank}(\rho)\ell$. At each irreducible input the inducing parabolic is in the table and its Levi projection is continuous. The induced object is admissible of finite length. Given the blocks $(Y_j,v_j)$ of the input Jacquet module, the list for the induced representation consists of two endpoint blocks $(S_p,u)$ and $(S_q,z)$ and the blocks $(Y_j,A v_j)$. The residual vectors $u,z$ can depend on the input. All lists are in the sense of `TableJacquetData.Expansion`.

`PairSeries` gives these lists for four operators. The table shows the endpoint indices and the prescribed residual columns. A dash denotes an unrestricted residual vector.

| Operator | Length | First endpoint | Second endpoint |
|---|---|---|---|
| $A$ | $d$ | $d,U$ | $d,Z$ |
| $U$ | $d-1$ | $d-2,$ — | $d,I$ |
| $Z$ | $d-1$ | $d,I$ | $d-2,$ — |
| $I$ | $d-2$ | $d-2,$ — | $d-2,$ — |

For $d=2$ the last row is replaced by $I=\mathrm{id}$. The index zero in the two middle rows is still meaningful, with exponent $-1/2$.

`StarPairSeriesStatement` assumes $d\ge 2$, positive GL rank, attached segment factors, the tower conditions, an actual Jacquet action and `PairSeries`. Then

$$FA=AF+U+Z,\qquad FU=UF+I,\qquad FZ=ZF+I,\qquad FI=IF,$$

and $I$ has no zero column on the irreducible basis. These are the one-cuspidal projections in `ECR.PairDerivative`, with the additional nonvanishing needed for the bounded segment argument. The two-endpoint lists model the unprojected contribution of a centered segment on a conjugate self-dual line and its endpoint deletions. They are hypotheses. The result does not establish a geometric lemma for a given family of groups.

This is a derived step for the derivative calculations in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.5, pp. 131–132, and Appendix C, Theorem C.1.1 and Remark C.1.2, pp. 166–167, and Theorem C.4.4(1), pp. 175–176.
