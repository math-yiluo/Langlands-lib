# Reading one Jacquet column on a specified Levi

`InitialFiberStatement` is a derived step toward the reconstruction by an ordered induction in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. It describes one cut of the word. It assumes `StarCuspidalSliceStatement`, `StarProductQuotientStatement` and `StarTensorLabelsStatement`.

Consider a packet table with Jacquet data $D$ over a local field $E$ and operators $N$ satisfying `D.Actual N`. Fix $b,d$ such that $n=D.\mathrm{rank}(b)>0$ and $\rho=D.\mathrm{seg}(b,d)$ is irreducible supercuspidal. Choose a Levi $L$ given by $D$ for the transition from $H$ to $H'$ of rank $n$. Its coordinates identify $M$ with $\mathrm{GL}_n(E)\times G_{H'}$.

For every admissible irreducible residual label $\tau$ of $G_{H'}$, `datum` pulls $\rho\boxtimes\tau$ back to $M$ using the chosen model of $\tau$. It is irreducible. Its class $t(\tau)$ depends injectively on $\tau$. For every admissible finite-length smooth complex $M$-module, the range of $t$ satisfies `InitialProjection.Detects`. A subrepresentation with some factor in that range has a simple quotient in the same range, possibly with a different residual label.

`InitialFiber.read` restricts the natural multiplicity vector on all table labels to $H'$ and sends each residual basis element to the integral generator at $t(\tau)$. For each label $\pi$ of $G_H$, let $J$ be the normalized Jacquet module of its model along $L$. Whenever $J$ has finite length, the vector of its composition factors filtered to the range of $t$ equals
$$
\mathrm{read}_t\bigl(N(b,d)[H,\pi]\bigr).
$$
Here $[H,\pi]$ denotes the unit vector. This last equality holds without any extra admissibility hypothesis on $J$.
