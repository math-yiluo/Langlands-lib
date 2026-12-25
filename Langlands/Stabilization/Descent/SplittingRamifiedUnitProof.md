# Proof of compact lifting and cancellation

`splittingRamifiedUnit` proves `SplittingRamifiedUnitStatement`, following the compact argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.2.1(ii), p. 777.

## A common Frobenius and the integral lift

Use `Langlands.Endoscopy.Weighted.unramifiedUnitLang` to choose a single Galois element $\sigma$ for the source and kernel models. For each model the theorem characterizes the elements admitting an integral solution of

$$
(\sigma b)^{-1}b=a
$$

by the condition `PeriodicDefect`. This condition says that a positive iterate of $z\mapsto(\sigma z)a$ sends $1$ to $1$.

For $x\in p(J)^\Gamma$ choose $y\in J$ with $p(y)=x$. The element $(\sigma y)^{-1}y$ belongs to $J\cap\ker p$, since $x$ is fixed. Write it as $i(a)$ with $a\in J_0$. In the source model $i(a)$ has a solution $y$, so it has a period. The injection $i$ intertwines the two iteration maps for $a$ and $i(a)$. Hence the same period works for $a$ by injectivity (`pull_period`). The kernel model now gives $b\in J_0$ with $(\sigma b)^{-1}b=a$.

The corrected lift $y i(b)^{-1}$ still belongs to $J$ and maps to $x$. The equality of the two defects makes it fixed by $\sigma$. Every Galois conjugate of this integral point is a nonnegative iterate of $\sigma$ on it, by the same Library theorem. This proves rationality (`lift_fixed`).

## Conjugation of the twisted unit

Write $c=j(a)e$ and suppose $q(y)$ is rational. For every $\tau\in\Gamma$, the element $(\tau y)y^{-1}$ lies in $\ker q$ and so is fixed by $\theta$. Since $\theta$ commutes with $\tau$ and the torus is abelian, $y\theta(y)^{-1}$ is Galois fixed. Its image under $j$ lies in $K$.

Translation of $e$ by $j(a)$ does not change the twist on the image of the torus, by commutativity. In the chart at $c$, conjugation by $g=j(y)$ takes $k$ to

$$
g k\,\operatorname{ad}_c(g)^{-1}
=(gkg^{-1})\,j(y\theta(y)^{-1}).
$$

The first factor lies in $K$ by the normalizer hypothesis and the second by the preceding calculation. This proves inclusion in $Kc$ (`conj_mem`). Applying the same argument to $y^{-1}$ gives equality.

## Vanishing

For any $x\in D$ take the rational integral lift just constructed and lift it further along $q$ to $y$, using that the range of $q$ is $J$. The stability of $C=Kc$ under conjugation allows the transport identity to be read as $r_C(\pi(x)d)=r_C(d)$. Applying $r_C$ to the character law gives $\chi(x)r_C(d)=r_C(d)$. A nonzero value would force $\chi(x)=1$ for every $x$, contradicting nontriviality. The private lemma `cancel` derives `RamifiedUnitCancellation` in this way from any such lifting property, and `splittingRamifiedUnit` applies it to the lift given by `lift_fixed`.

Source identifier `moeglin-waldspurger-2016-twisted-stabilization-2`, VII.2.1(ii), p. 777.
