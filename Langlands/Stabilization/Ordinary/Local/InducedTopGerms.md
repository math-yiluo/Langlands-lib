# Comparison of the two top germs on induced distributions

`InducedTopGermsStatement` treats $R\subset M\subset G$ over a nonarchimedean local field of characteristic zero. Use the data `InducedRows` for proper induction from $R$ to $M$, including ordinary and individual endoscopic descent, and write $i=c^*$ for the transpose of the normalized constant term from $M$ to $R$. Fix germ centres $A,D,B$ for $R,M,G$ respectively, with the semisimple fibre at $A$ mapping into that at $D$. Assume the local comparison and germ pair induction hypotheses on the given domains. Assume `PairedGermExpansion` at $D,B$ for the chosen family of intermediate terms and top terms $g^E,g$.

Let $N$ be the germ filter at $D$ restricted to the space `equisingularSupport L` of sums over rational equisingular classes of $M$ relative to $G$. On the common filter of geometric distributions $\delta$ near $A$ with $i\delta$ near $D$ in $N$, the conclusion is
$$
 g^E(i\delta)=g(i\delta)\in B.\mathrm{distributions}.
$$
The common filter is the infimum of the geometric germ filter at $A$ and the pullback of $N$ along $i$. Equality holds simultaneously for all ambient tests.

There is a more direct description when a continuous map $d$ of class parameters sends $A.c$ to $D.c$ and carries the parameter of each regular index in the Levi chart to that of its regular ambient image. For every set $S$ of parameter values in $M$, induction then maps `supportedOn` over $d^{-1}(S)$ into `supportedOn` over $S$. On the subspace $W$ of geometric distributions on $R$ whose inductions belong to `equisingularSupport L`, induction tends to $N$ from `A.near W`. The same top comparison therefore holds on `A.near W` without a separate proximity requirement on the induced input.

The origin is the induced branch of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.8.5, p. 421, using II.2.11–12, pp. 274–275. The formulation uses the defect expansion of Arthur, *A stable trace formula III*, §3, (3.3)–(3.4), pp. 30–31, and descent on induced arguments, p. 34. It derives comparison from the integral descent data and cancellation of intermediate terms. It leaves open which individual transfers are induced and how to construct the paired expansions and the descent data.
