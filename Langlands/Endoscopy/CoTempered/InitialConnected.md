# Connected induction and Jacquet counts on associated Levis

`InitialConnectedStatement` is a local calculation toward the use of Aubert duality in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. It combines `InitialTransportStatement`, `InitialLeviStatement` and `InitialChartStatement` at specified tensor factors. The conclusion compares actual Jordan–Hölder multiplicity predicates in the table.

Use a packet table $B$ with ambient and residual indices $H,H'$, general linear factor $\mathrm{GL}_m(E)$ over a field with a topology, and a rational chart $D$ over a nonarchimedean local field $F$. The chart field and the table groups have universe $g$, and the model spaces have universe $\max(g+1,r)$ with arbitrary $r$. Let $e$ be a topological group isomorphism from the chart's points to the ambient table group, all of whose elements lie in its distinguished identity subgroup. Fix a simple root subset $J$, a finite enumeration of the relative Weyl group and a normalizer element $n$ lifting `longestRep` for $J$. Write $J'$ for the associated subset and $f:M_J\to M_{J'}$ for $x\mapsto n^{-1}xn$.

Let $P'$ be a table Levi matching the three subgroups at $J'$ under $e$. Take an irreducible admissible smooth complex representation $Y$ of the general linear factor and two residual labels $\tau,\tau'$. The hypothesis `Match.Image` is the one identity

$$D_{J'}[Y\boxtimes\tau]=\pm[Y\boxtimes\tau']$$

on the exact finite-length group of $M_{J'}$, for every choice of finite-length witnesses. Both tensors use `Match.datum` for $P'$. The operator is the unadjusted canonical Levi operator. This input does not require a comparison on any ambient representation.

For each ambient label $\pi$, let $\pi'$ be its connected dual under `D.atGroup e hc`. For every natural number $a$ the following comparisons hold.

* The induction along $P'$ from $Y\boxtimes\tau$ has multiplicity $a$ at $\pi$ if and only if induction along the same $P'$ from $Y\boxtimes\tau'$ has multiplicity $a$ at $\pi'$.
* For restriction take a table Levi $P$ of the same indices and rank matching the three subgroups at $J$. Write $c,c'$ for the product coordinates of the two rational Levis through $e$ and the respective table identifications. Suppose $c'(f x)=(\phi(c(x)_1),\psi(c(x)_2))$ for group endomorphisms of the two factors. Suppose $Y\circ\phi$ is equivalent to an irreducible admissible smooth $Z$ and the representative of $\tau'$ composed with $\psi$ is equivalent to itself. Then the Jacquet module of $\pi$ along $P'$ has multiplicity $a$ at $Y\boxtimes\tau$ if and only if that of $\pi'$ along $P$ has multiplicity $a$ at $Z\boxtimes\tau'$.

In applications the two general linear factors can represent opposite exponents. Identifying those models and verifying the tensor identity for the chosen residual labels remain hypotheses here. The comparison concerns a connected ambient chart.
