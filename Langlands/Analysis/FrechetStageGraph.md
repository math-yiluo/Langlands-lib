# Closed comparison graphs for countably many Fréchet stages

`FrechetStages Y` consists of continuous complex linear maps
$B_i:E_i\to Y$ from countably many spaces covering $Y$. The spaces
$E_i$ are Fréchet over the reals, with a compatible complex module
structure. This permits kernels in the maps $B_i$ and requires no
separation hypothesis on the ambient space $Y$.

Let $X$ have the same Fréchet and module hypotheses. For a complex linear
map $T:X\to Y$, assume that for each $i$ the real subspace
$$G_i=\{(x,z)\in X\times E_i:T x=B_i z\}$$
is closed. `FrechetStages.continuous_of_closed` proves that $T$ is continuous
and that one $B_i$ has range containing the entire range of $T$.

Indeed, the first projections $G_i\to X$ are continuous real linear maps
with Fréchet domains. Together they cover $X$. By `LinearCover.open_stage`,
one is a surjective open map and thus a quotient map. The composite with
$T$ is the continuous map $B_i$ applied to the second projection. This
proves continuity and gives the range inclusion without selecting a
continuous section.

`continuous_of_coordinates` checks closedness by testing equality with a
separating family of complex-valued functions on $Y$. Only their composites
with $T$ and with each $B_i$ need to be continuous. This criterion is
motivated by the comparison of test function and orbital support stages in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.2(1), p. 121, where regular evaluations can serve as coordinates.
