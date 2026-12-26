# Lifting a nonzero Jacquet entry through normalized induction

Fix the table, a local field $E$, and one segment model $Y=D.\mathrm{seg}(\rho,d)$ of positive rank $n=D.\mathrm{rank}(\rho)$. Assume that $Y$ is irreducible and supercuspidal. For each chosen parabolic $L$ with Levi $M\simeq\mathrm{GL}_n(E)\times G_{H'}$ inside $G_H$, `TableLevi.LiftConditions` requires unimodularity of the closed unipotent subgroup and admissibility of the normalized Jacquet modules of the irreducible models at $H$.

For a residual label $q=(H',\tau)$, `TableLevi.induced` is normalized smooth induction of the pullback of $Y\boxtimes\tau$ to $M$, with $\tau$ represented by its table model. `TableJacquetData.InductionCount` counts the factors isomorphic to the model of $p=(H,\pi)$ in a composition series of this induction. When the table has no such parabolic the required count is zero. `ActualInduction` requires these counts on every basis vector of the operator $I$ for this fixed $(\rho,d)$. The group universe is $g$ and representation spaces have universe $\max(g,r)$, which accommodates smooth induction.

Let $F=\mathrm{jac}(\rho,d)$ for a family satisfying `TableJacquetData.Actual`, and let $[p]$ denote the basis vector of $p$. Under these hypotheses `StarTableLiftStatement` asserts

$$ F[p]\ne0\quad\Longrightarrow\quad
\exists q,\quad [q]\le F[p]\quad\text{and}\quad[p]\le I[q]. $$

The same $q$ satisfies both inequalities. It may differ from the label first witnessing nonvanishing. This is the `lift` clause of `Packet.CuspidalDerivative`. The commutation formula and the existence of the two operators are separate issues.

The statement isolates the one-step embedding argument following Definition C.2.1 of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Appendix C, pp. 167–168. The proof of Lemma C.2.2 there passes from a Jacquet quotient to induction by Frobenius reciprocity. Here one retains a specified supercuspidal factor in a quotient and reads the resulting nonzero map as positivity of an actual induction count.
