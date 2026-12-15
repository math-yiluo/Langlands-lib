# Compact averages along an Iwahori contraction

`ContractingAverage.avg` integrates an ambient complex function on a compact subgroup against probability Haar measure. In a second countable Hausdorff nonarchimedean group, let $K$ be compact open, $M$ closed and normalizing $N,O$, and $g$ central in $M$. Assume `IsIwahoriContraction K N M O g` and also that for every open subgroup $L$ some power of conjugation by $g$ takes $K\cap N$ into $L$. For every locally constant $K$-conjugation-invariant $\Phi$, `ContractingAverage.avg_eq_levi` gives

$$
\int_K \Phi(xg)\,dx = \int_{K\cap M} \Phi(mg)\,dm.
$$

`ContractingAverage.contractingAverage` proves `ContractingAverage.ContractingAverageStatement` in this form. This internal lemma derives a compact integration step for the contracting trace argument of Flicker and Kazhdan, *Metaplectic correspondence*, §21, from Iwahori factorization and Haar invariance.

Put $f(x)=\Phi(xg)$ and $\alpha(x)=gxg^{-1}$. Then $f(uy)=f(y\alpha(u))$ for $u\in K$. Factor $K$ in the order $N,M,O$ by inversion and write $Z=(K\cap M)(K\cap O)$. It is stable under $\alpha^{-1}$. Replace $K$ by $H=K\cap\alpha(K)$. This retains $Z$ and contains $\alpha(K\cap N)$. For $x=uz$ in the factorization, the average of $f(xy)$ over $y\in H$ equals the average of $f(zy\alpha(u))$, hence the average of $f$ on $H$. Integrating this identity in $x\in K$ and using Fubini gives the same average on $K$. If $x\in H$, its factor $u$ belongs to $H\cap N$ and $\alpha^{-1}(u)\in K\cap N$. Thus the factorization persists, and each step decreases by one the number of contractions needed to place this factor in a prescribed open subgroup.

Repeat for $x\mapsto f(x^{-1})$ with $\alpha^{-1}$ and $O$, using inversion invariance of probability Haar measure. This keeps $K\cap M$ and makes both outer factors small. The tube lemma and local constancy give $f(omuy)=f(my)$ uniformly for $m,y\in K\cap M$ when $o,u$ are sufficiently small. Averaging in $y$ and using Fubini once more finishes the proof.
