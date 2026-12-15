# Conjugacy into the Levi part of a contracting double coset

In a second countable locally compact Hausdorff nonarchimedean group let $K$ be compact open, $N,M$ closed subgroups and $O$ a subgroup, with $M$ normalizing $N$ and $O$. Assume $g$ centralizes $M$ and satisfies `IsIwahoriContraction` for $(N,M,O)$ at $K$ and at arbitrarily small open subgroups. Then `kpContractingConjugacy` proves `KPContractingConjugacyStatement`, namely

$$
KgK\subseteq \{u(mg)u^{-1}:u\in K,\ m\in K\cap M\}.
$$

This internal consequence of `ContractingAverage.contractingMeasure` uses the indicator of the set on the right. That set is compact and invariant under conjugation by $K$. The indicator takes value one on $(K\cap M)g$, so the equality of distributions gives value one almost everywhere on $Kg$ for translated probability Haar measure. Since the indicated set is closed and every nonempty open subset of $K$ has positive measure, it contains all of $Kg$. Finally $agb$ with $a,b\in K$ is conjugate by $b^{-1}$ to $(ba)g$.
