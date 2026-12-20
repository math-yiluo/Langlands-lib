# Common representatives for the two radical quotients

`Langlands.Endoscopy.CoTempered.MainDiagram.radicalComparison` proves
[`RadicalComparisonStatement`](RadicalComparison.md). This is the canonical
homeomorphism used in Step 3 of the proof of AGIKMS, Theorem 6.5.1,
pp. 115–116, with a measure comparison conditional on the two coordinate
formulas in the statement. The quotient display is on p. 116 of
*Local intertwining relations and co-tempered A-packets of classical groups*,
`agikms-2410-13504-v3-pdf` (SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

## The representative of a refined coset

Write $N$ for the maximal radical, $N_0$ for the refined radical and
$L=M\cap N_0$. Set $H=N\cap wNw^{-1}$ and $H_0=N_0\cap wN_0w^{-1}$.
The refinement equality $N_0=LN$ gives $N\subseteq N_0$ by
`NestedParabolic.unipotent_le`. Conjugation preserves the inclusion, so
$H\subseteq H_0$. Thus inclusion induces a map $f$ from $H\backslash N$
to $H_0\backslash N_0$. For left cosets, $[a]=[b]$ means that $ba^{-1}$
belongs to the subgroup. Since `Reflection.positive` gives $L\subseteq H_0$,
we have $f([n])=[y]$ whenever $yn^{-1}\in L$.

The map $n\mapsto f([n])$ on $N$ is injective. Indeed, if $a,b\in N$
have the same refined coset, then $ba^{-1}$ lies in both $N$ and
$wN_0w^{-1}$. By `Reflection.opposite` this forces $ba^{-1}=1$.

Let $p:P\to M$ be the outer Levi projection. For $y\in N_0\subseteq P$,
`projection_inv_mul_mem` gives a representative
$$
r(y)=p(y)^{-1}y\in N.
$$
By `NestedParabolic.projection_mem`, $p(y)$ lies in $N_0$, so
$yr(y)^{-1}=p(y)\in L$. Hence $f([r(y)])=[y]$. Injectivity on $N$ now
shows that $r$ is constant on each refined coset and that $r(n)=n$ for
$n\in N$. The induced map $[y]\mapsto[r(y)]$ is inverse to $f$.
Both maps are continuous by `Continuous.quotient_map'`, since the inclusion
is continuous and $r$ is obtained by inversion and multiplication from the
continuous projection and the inclusion into $P$.

## Transporting the measures

Let $q$ and $q_0$ denote the quotient projections. The representative
formula gives $f\circ q\circ u=q_0\circ u_0$ on the common parameter
space. The homeomorphism is Borel measurable, and the two `MeasurePreserving`
hypotheses supply measurability of the coordinate maps to the quotients.
Applying `Measure.map_map` gives
$$
f_*\nu=f_*((q\circ u)_*\mu)=(q_0\circ u_0)_*\mu=\nu_0.
$$
This computation uses only the pushforwards on the quotients and requires
no measurability assumption on the chosen representatives themselves.
