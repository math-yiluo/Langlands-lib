# Injectivity by descent through the Levi filtration

`Langlands.Endoscopy.SimultaneousTransfer.filteredInjectivity` proves
[`FilteredInjectivityStatement`](Filtration.md#three-reductions). It isolates
the kernel argument in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.4.2, p. 76, I.4.11(i) and I.4.12 (1)–(3),
pp. 95–97 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The diagram, its coverage, the source grading, comparison of the transfers
and cuspidal detection on the proper Levis and the ambient space are inputs.

Let $T$ be the elliptic transfer and $U$ the extended transfer. Since $T$
is linear, it suffices to prove that $Tx=0$ implies $x=0$. By `Comparison.top`,
the top coordinates of $Ux$ are those of $Tx$. Thus the relevant and
irrelevant restriction equations for $Tx$, together with the invariance
of $Ux$, put $Ux$ in `D.simultaneous`. Its projection is $Tx=0$. By coverage
and [`projectionInjective`](ProjectionInjective.md), $Ux$ equals the zero
family in this subspace, hence also in the ambient product.

Write $C_p$ for the constant term at a proper Levi $p$. For this fixed $x$,
let $B_n$ denote `L.sourceBelow n x`, meaning $C_p x=0$ whenever
$\deg p\ge n$. We prove $B_n\Rightarrow B_0$ by induction on $n$. The base
case is immediate. Assume $B_{n+1}$ and take a representative $p$ of degree
$n$. By `SourceGrading.leading`, $C_p x$ lies in the prescribed invariant
cuspidal subspace. For every pair index $i$ labelled by $p$,
`Comparison.levi` gives

$$
\operatorname{transfer}_{p,i}(C_p x)=(Ux)_i=0.
$$

`ProperDetection` therefore gives $C_p x=0$ for each such representative.
`SourceGrading.detect` now gives $B_n$ for all proper Levis, so the induction
hypothesis gives $B_0$.

Finally `Layers.bounded` supplies $N$ strictly above every proper degree.
Then $B_N$ holds vacuously, and $B_0$ follows. Every degree is nonnegative,
so $x$ belongs to $\bigcap_p\ker C_p$, the ambient cuspidal subspace.
The assumed detection by $T$ on this subspace gives $x=0$.
