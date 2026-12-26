# Variation of regular orbital integrals from compactness and boundedness

This module derives the last three clauses of `OrbitalsStatement` ([Orbitals](Orbitals.md))
for the normalized orbital integrals `Kernel.J`: local constancy near regular points,
compact support on each regular Cartan subalgebra, and a uniform bound on the regular
locus. Each derivation takes its analytic or geometric input as a hypothesis: the
statements of [CartanCompactness](CartanCompactness.md) and [OrbitalBound](OrbitalBound.md),
a finite family of Cartan representatives (`Cartans`, see [Analysis](Analysis.md)), and,
for local constancy, three facts about a regular point and its Cartan subalgebra stated
in the hypotheses of `Kernel.J_eventually`. The invariance `Kernel.J_smul` and the
conventions come from [OrbitalConvergence](OrbitalConvergence.md).

The three deductions `Kernel.J_bounded`, `Kernel.J_cartan_hasCompactSupport` and
`Kernel.J_eventually_cartan`/`Kernel.J_eventually` assume that $F$ has characteristic
zero and that $G$ is connected reductive (`[CharZero F]`, `IsConnectedReductive G`):
the statements used as their premises quantify only over such fields and groups. The
transport results for actions and for equal stabilizers, `eventually_add_eq`,
`torus_inv_smul_of_sendsTorus` and `self_mem_cartan` keep their broader scope.

Notation as there: $F$ is a nonarchimedean local field, $G$ an affine group scheme
locally of finite type over $F$, $\mathfrak g$ = `Space G` with the adjoint action of
$G(F)$ = `rationalPoints G`; for
regular $X$, $\mathfrak t_X$ = `Cartan G X` $=\ker\operatorname{ad}X$, $T_X$ = `torus G X`
its stabilizer in $G(F)$, $D$ = `lieDiscriminantFactor F`, and
$$J(X,f) = D(X)\int_{T_X\backslash G(F)} f(a^{-1}\cdot X)\,d\nu_X(a),$$
with $\nu_X$ the quotient measure of `P.measures`, and $J(X,f)=0$ for $X$ not regular.

## Test functions

- `eventually_add_eq`: on a topological additive group, a locally constant function $f$
  with compact support has a neighbourhood $W$ of $0$ with $f(y+w)=f(y)$ for all $y$ and
  all $w\in W$. Each point $y$ of the support has a neighbourhood $O_y$ on which $f$ is
  constant, so $f(y'+w)=f(y')$ for $(w,y')$ near $(0,y)$; compactness of the support
  makes one neighbourhood of $0$ serve for all $y$ in it (Mathlib's
  `IsCompact.eventually_forall_of_forall_eventually`). Requiring this also for $-w$
  covers the points $y$ outside the support with $y+w$ inside it; if neither $y$ nor
  $y+w$ lies in the support, both values are $0$.

## Equal stabilizers

For a topological group $\Gamma$ acting on a set and two points $x,y$ with the same
stabilizer:

- `orbitQuotientCongr h` is the identity $\Gamma_x\backslash\Gamma\to\Gamma_y\backslash\Gamma$
  as a homeomorphism of quotients; `orbitQuotientCongr_mk` computes it on cosets.
- `orbitalIntegral_map_orbitQuotientCongr`: for Borel measurable structures on the two
  quotients, if $f_2(a^{-1}y)=f_1(a^{-1}x)$ for every $a\in\Gamma$, the orbital integral
  of $f_2$ at $y$ for the image measure equals that of $f_1$ at $x$, by the change of
  variables along the homeomorphism.
- `isCompatible_map_orbitQuotientCongr`: for this lemma assume that the common
  stabilizer is closed in $\Gamma$ (the Lean statement takes closedness of $\Gamma_x$
  and of $\Gamma_y$), and use the Borel measurable structures on $\Gamma$ and on both
  quotients. Let $dg$ be a measure on $\Gamma$, and $\mu_x$ on $\Gamma_x$ and $\mu_y$ on
  $\Gamma_y$ right invariant measures with the same image in $\Gamma$. If $\nu$ is
  compatible with $dg$ and $\mu_x$, the image of $\nu$ is compatible with $dg$ and
  $\mu_y$. Closedness makes the inclusions of the stabilizers measurable embeddings;
  compatibility alone does not supply it, and the homeomorphism and the previous item
  need no closedness. The quotient averages
  $\int_{\Gamma_y}\varphi(ka)\,d\mu_y(k)$ and $\int_{\Gamma_x}\varphi(ka)\,d\mu_x(k)$ agree,
  both being integrals over $\Gamma$ against the common image measure, so the
  integrability and the Weil formula carry over; nonvanishing, regularity and right
  invariance pass through the homeomorphism.

For the kernel:

- `Kernel.measures_congr_ν`: for coherent measures and regular $x,y$ with $T_x=T_y$,
  $\nu_y$ is the image of $\nu_x$. Coherence with $g=1$ says that the two torus measures
  have the same image in $G(F)$, and compatible quotient measures are unique
  (`IsCompatible.unique`).
- `Kernel.J_eq_of_torus_eq`: if moreover $D(y)=D(x)$ and $f(a^{-1}y)=f(a^{-1}x)$ for all
  $a\in G(F)$, then $J(y,f)=J(x,f)$.

## Uniform bound

- `torus_inv_smul_of_sendsTorus`: if $t\in T_x\iff gtg^{-1}\in T_y$ for all $t$
  (`SendsTorus G x y g`), then $T_{g^{-1}y}=T_x$, since $T_{g^{-1}y}=g^{-1}T_yg$.
- `Kernel.J_bounded`: assume `OrbitalBoundStatement`, let $X_1,\dots,X_n$ be Cartan
  representatives (`Cartans G`) and let the measures be coherent. The statement gives
  constants $c_i>0$ with $|J(Y,f)|\le c_i$ whenever $Y$ is regular and $T_Y=T_{X_i}$. A
  regular $X$ has some $i$ and $g$ with `SendsTorus G (X_i) X g`, so $Y=g^{-1}X$ is regular
  with $T_Y=T_{X_i}$, and $J(X,f)=J(Y,f)$ by `Kernel.J_smul`. Hence
  $|J(X,f)|\le 1+\sum_i c_i$ on the whole regular locus. This extends Harish-Chandra's
  bound on one Cartan subalgebra (Harish-Chandra, *Harmonic analysis on reductive p-adic
  groups*, notes by G. van Dijk, LNM 162, 1970, Part VI, §1, Theorem 13, p. 64) to all
  regular elements through the finiteness of the conjugacy classes of Cartan subalgebras.

## Compact support on a Cartan

- `self_mem_cartan`: $X\in\mathfrak t_X$, since $[X,X]=0$.
- `Kernel.J_cartan_hasCompactSupport`: assume `CartanPropernessStatement`, and let $X$ be
  regular. For the compact set $\operatorname{tsupport} f$ it gives a compact
  $C\subseteq\mathfrak t_X$ containing every $v\in\mathfrak t_X$ with
  $a^{-1}\cdot v\in\operatorname{tsupport} f$ for some $a$. For $v\notin C$ the orbit
  function $a\mapsto f(a^{-1}v)$ vanishes identically, so $J(v,f)=0$ whether or not $v$ is
  regular. Since $\mathfrak t_X$ is Hausdorff, $v\mapsto J(v,f)$ has compact support on
  $\mathfrak t_X$. This is the argument of R. E. Kottwitz, *Harmonic analysis on reductive
  p-adic groups and Lie algebras* (Clay Mathematics Proceedings 4, 2005), proof of
  Theorem 17.10, pp. 466–467.

## Local constancy

- `Kernel.J_eventually_cartan`: assume `CompactnessLemmaStatement`, coherent measures, a
  regular $X$, and two facts about $X$: every regular $v\in\mathfrak t_X$ has $T_v=T_X$,
  and near $X$ the points are regular with $D=D(X)$. Then there is a neighbourhood $U$ of
  $X$ with $J(v,f)=J(X,f)$ for every $v\in\mathfrak t_X\cap U$. Proof: the compactness
  lemma gives a neighbourhood $U_1$ of $X$ and, for $\omega=\operatorname{tsupport}f$, a
  compact $C\subseteq G(F)$ such that $a^{-1}\cdot v\in\omega$ with $v\in\mathfrak t_X\cap
  U_1$ forces $a^{-1}=ct$ with $c\in C$, $t\in T_X$. By `eventually_add_eq` and
  compactness of $C$ (joint continuity of the action, `RationalLie.adjoint_continuous`)
  there is a neighbourhood $W'$ of $0$ with $f(z+c\cdot w)=f(z)$ for all $z$, $c\in C$,
  $w\in W'$. Take $U$ to be the points $y\in U_1$ with $y-X\in W'$ that are regular with
  $D(y)=D(X)$. For $v\in\mathfrak t_X\cap U$, $v$ is regular, so $T_v=T_X$. If $a^{-1}v$ or
  $a^{-1}X$ lies in $\omega$ (apply the lemma to $v$ or to $X$), write $a^{-1}=ct$: since
  $t$ fixes $v$ and $X$ and the action is linear,
  $f(a^{-1}v)=f(c\cdot X+c\cdot(v-X))=f(c\cdot X)=f(a^{-1}X)$; otherwise both values are
  $0$. Then `Kernel.J_eq_of_torus_eq` applies. The compactness input is
  Harish-Chandra's Lemma 25, loc. cit., Part VI, §1, p. 64; the uniform constancy
  argument is that of Kottwitz, loc. cit., proof of Theorem 17.11, p. 467, with
  Lemma 15.1, p. 457.
- `Kernel.J_eventually`: if, in addition, every point near $X$ is conjugate to a point of
  $\mathfrak t_X$ in any prescribed neighbourhood of $X$ (for each neighbourhood $U$ of
  $X$, eventually near $X$ every $y$ is $g\cdot v$ with $g\in G(F)$ and $v\in\mathfrak t_X\cap
  U$), then $J(\cdot,f)$ is constant near $X$: $J(y,f)=J(g\cdot v,f)=J(v,f)=J(X,f)$ by
  `Kernel.J_smul`. The conjugacy hypothesis is the local surjectivity of
  $G(F)\times\mathfrak t_X\to\mathfrak g$, $(g,v)\mapsto g\cdot v$, at $(1,X)$; see
  Kottwitz, loc. cit., §7.6, p. 423.
