# Induction columns for a fixed GL representation

Fix a packet table, Jacquet data $D$ and a smooth representation $S$ of $\mathrm{GL}_n(E)$. `D.InducedColumns S A` means that at every listed Levi with residual group $H$, the column of $A$ at $b\in\mathrm{Irr}(H)$ is the ambient constituent vector of normalized induction of $S$ with the model of $b$. This includes admissibility, finite length, the Jordan–Hölder multiplicities in the target group and vanishing in all other groups.

`StarInducedColumnsStatement` assumes `D.Tower` and that for each $H,b$ there is a listed Levi for which this induction is admissible of finite length. Then there exists a unique $\mathbb N$-linear endomorphism of the direct sum on the irreducibles of the table satisfying this column condition. No irreducibility of $S$ is required.

This is a formal construction of the operator needed to compare induction and derivatives in AGIKMS §7.5, pp. 131–132 and Appendix C, Theorem C.1.1 and Remark C.1.2, pp. 166–167 and Theorem C.4.4(1), pp. 175–176. The tower and finiteness hypotheses make explicit what is used to assemble the single inductions.
