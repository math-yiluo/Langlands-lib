# Stable comparison at the two unitary embeddings

Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Propositions 6.1.3–6.1.4 (pp. 154–157), describes the compatibility of transfers at the two signs. The stable terms compared in §6.4, Propositions 6.4.6–6.4.7, enter the restricted global comparison in §8.4, (8.4.1). `LateUnitaryPairStatement` isolates the linear descent step in this argument.

For an elliptic GL parameter assume lower rank induction, separation and injectivity of the Hecke label, and the specialized comparison of classes. `UnitaryPair` has two distinct simple data $d,e$, an injection of the simple data into two signs, weight $1/2$ at every simple datum and surjective projections $p,q$ from the respective symmetric test spaces to one complex vector space $M$. In odd degree $M$ must be trivial. These are explicit hypotheses modelling the two embeddings and the common image of Levi descent.

`Spans` requires that pairs with $p(f)=q(g)$ belong to the span of `matched` pairs. Each generator comes from one twisted test with matching transfers, an independent twisted evaluation with the requisite lower product inputs, and a prediction at $d$ given by a fixed linear form $T$ on the first space. This assumes the comparison inputs only on generators.

The simple data are exhausted by $d,e$. For the actual class contributions $V_d,V_e$ restricted to symmetric tests, there exists a linear form $\Lambda$ on $M$ such that

$$V_d(f)=T(f)-\Lambda(p(f)),\qquad V_e(g)=\Lambda(q(g)).$$

`UnitaryPair.other` computes this form using any chosen preimage under $q$. In odd degree the conclusion includes $\Lambda=0$, $V_d=T$ and $V_e=0$. In even degree elimination of the common form needs further information. Construction of the transfer spaces, the span and the twisted evaluation is outside this statement.
