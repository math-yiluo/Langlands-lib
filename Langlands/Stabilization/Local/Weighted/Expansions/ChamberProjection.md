# Projection of the weighted character of a rational chamber system

This is the compact test calculation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.2.6 (1),
printed pp. 336–338. It expresses the compact twists on the test function
and computes the small side in the restricted induced representation.

Let $H=X.G(F)$ over a non-archimedean local field of characteristic zero.
Take a source Levi $M$, rational chambers $C$, an admissible character of
$X$, full height lattices $Λ,Γ$ for $M,X$, and cofinal compatible regular
weight blocks for every `TemperedOmega` representation of $M$. Use an
untwisting extension $G\xrightarrow{i} H\xrightarrow{q}D$ with point $t_0$
and $d=q(t_0)$. The topological groups $G,D$ are locally compact, Hausdorff,
totally disconnected and second countable, with $D$ abelian. Haar measures
on $G,H,D$ satisfy `LevelVolume`, using the source measure on $H$.

Use `HeightAxes` for a splitting $j:Λ\simeq Δ\times N$, a compact open
$K\subset D$, height $h:D\to N$ and the three probability measures
$dq,du,dt$ on the dual tori, with $dt$ Haar. Require a map $p:Γ\to N$
whose composition with the Levi projection is $j_2$ and whose composition
with the based ambient height is $h\circ q$. Write $l(s)=\mathrm{join}(s,0)$.
The unitary extensions of continuous characters of $K$ come from the axes.

`ChamberProjectionStatement` constructs the weighted family $J$ of $C$.
For each tempered input it supplies the compact picture with induced
action $P_t$, origin $O_t$ and weight $W_t$ realizing $J_t$. The restricted
actions are admissible. For every compact test $f$ put $g(y)=f(i(y)t_0)$,
$φ_χ(y)=\widetilde χ(q(y))f(y)$ for continuous $χ$, and $φ_χ=0$ at all
other algebraic character indices. Only finitely many functions
$t\mapsto J_t(φ_χ)$ are nonzero. Set

$$ I_t=\operatorname{tr}\big((P_t\circ i)(g)P_t(t_0)O_t W_t\big). $$

For every $x$ with $j_2(x)=h(d)$ the formula is

$$
\int e^{-\langle s,j_1(x)\rangle} I_{l(s)}\,dq(s)
=\frac{1}{\operatorname{vol}(K)}\sum_χ\widetilde χ(d)^{-1}
\int e^{-\langle t,x\rangle} J_t(φ_χ)\,dt.
$$

The phases are the imaginary torus characters in `Spectral.phase`.
The calculation uses the ambient weighted operators on the restricted space.
Identifying these with weights constructed independently from small-group
chambers and passing to almost compact tests are separate steps.
