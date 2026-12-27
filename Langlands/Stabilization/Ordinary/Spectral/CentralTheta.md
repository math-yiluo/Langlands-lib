# Central characters in the recursive stable theta map

In Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.2.2, pp. 957–958, formula (1) defines stable theta
by subtraction. The following two unnumbered integrals give the central
character version. The support and translation arguments refer back to
VIII.1.6(3)–(4), p. 948. The Schwartz assertion for the stable map is in
VIII.2.4, opening paragraph, p. 960, using VIII.1.7(1),(3), p. 951, and
VIII.1.8(1), p. 952. The quotient estimate here is motivated by Arthur,
*A stable trace formula III*, §4, proof of Lemma 4.3, pp. 56–57.

## Ordinary inputs

`CentralTheta` uses a finite partially ordered family of `LeviChart`s,
with compact orbital classes as ordinary inputs, compact maps $K$ and
stable system $S$. Fix a node $j$ for the ambient group and an orbital
chart $O$ for the bottom group. Write $p$ for the output projection to
$O$'s almost compact quotient, and $\phi_i$ for the initial ordinary
maps. The following are assumptions.

* The compact theta maps satisfy the recursion of VIII.1.5(1), p. 946.
  Stable subtraction of the projected compact theta row descends at each
  proper child.
* `CentralHeightProjection` gives a projection $P$ of heights and a
  matching continuous surjection $r:C\to Z$ of the central subgroups,
  with compact central height fibres on the ambient side.
* Each ambient height multiplier $b$ and each $c\in C$ give a
  `ThetaChange`, with input operator at $j$ respectively the height
  cutoff and $L_c f(g)=f(c^{-1}g)$. On every $p\phi_i$ the first change
  multiplies evaluation at $y$ by $b(P(H(y)))$, where $H(y)$ is the
  height of that orbit. For the second, evaluation of the changed output
  at $r(c)\cdot y$ equals the original evaluation at $y$.

`ordinary` applies `S.stableTheta` to the class of a compact input at
$j$. Theorems `height` and `translate` propagate the two evaluations to
this recursive output via `ThetaChange.stableTheta_change`. In particular,
ordinary output classes admit compact representatives on each central
height coset by `CentralHeightProjection.restrict`.

## Descent and estimates

Take closed central subgroups, fixed Haar measures $dc,dz$, smooth
unitary characters with $\omega(r(c))=\chi(c)$, and compatible orbital
translations on $O$. If $F(g)=\int_C\chi(c)f(cg)\,dc$, then
`central` and `eval_central` give a linear map satisfying
$$
(\Theta F)(y)=\int_Z\omega(z)\,\mathrm{ordinary}(f)(z\cdot y)\,dz
$$
for every compact lift $f$. The character convention on the tests is
inverse equivariance. Independence of the lift follows from orbital
descent. `central_cut` moves a multiplier invariant under ambient central
height shifts through both integrals. It assumes the original and cut
inputs are central tests. Surjectivity of $r$ makes the multiplier constant
along each translated output orbit.

For a full discrete height lattice $\Lambda$ in a finite-dimensional real
normed space, `rapid` uses Haar probability on the parameter torus. Assume
for the specified matching forms $T$ that the height components of
$p\phi_i(f)$ evaluated by $T$ are Fourier coefficients of a coroot-rational
function with smooth imaginary restriction (`IsWeightedFourier`). Matching
means $T([L_z g])=\omega(z)T([g])$ on compact tests. By
`stableTheta_height` the recursive ordinary output has rapidly decreasing
coefficients. `rapid_orbitalPeriodization` gives the corresponding bound
after descent. With any section of $\Lambda$ modulo the central periods,
the coefficients $a(x)$ obtained by applying $T$ to the chosen components
satisfy $\sup_x |a(x)|(1+\|x\|)^n<\infty$ for every natural $n$ in the
quotient norm.

This argument keeps the group measures fixed and does not construct the
initial weighted character transforms or prove stability at the proper
children. Its output is a class in the specified orbital chart. Any
identification of that chart with a particular stable orbital space is
additional data.
