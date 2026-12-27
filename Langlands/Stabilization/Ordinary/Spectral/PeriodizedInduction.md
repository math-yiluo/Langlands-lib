# Induced distributions and cuspidality after central averaging

Arthur, *A stable trace formula III*, §3, Proposition 3.1(a), (3.1),
pp. 29–30 and 33–34, proves cuspidality by applying descent to a
distribution induced from a proper Levi. This is used in §4, proof of
Lemma 4.3, p. 57. See also Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, VIII.4.4 (1), p. 975 and the
end of the proof on p. 977. Here we apply the descent argument under
the central integral of [PeriodizedGerms](PeriodizedGerms.md), using
the averaging convention of VIII.2.2 after (1), pp. 957–958.

For each `InducingLevi` let $c_j$ denote the constant term from the
compact orbital quotient of $M$ to that of $R_j$. The class parameter
on the latter is $p_j$. Define `inducedSpan` by
$$
  U=\sum_j c_j^*\left(\sum_y D_{p_j,y}\right),
$$
where $D_{p_j,y}$ is the annihilator of the classes vanishing near
the fibre of $y$ in the sense of `classFilter`. Both sums are
algebraic. This construction needs no compatibility between parameter
spaces for different Levis.

`HasDescent` requires a `ProperDescent` diagram with the given
constant term. In particular the split spaces are strictly nested,
ordinary and endoscopic descent data are supplied, and comparison on
the proper ambient Levis is assumed. In `inducedSpan_le_ker` the
proved endoscopic induction and descent geometry laws give
`ProperDescent.induced` on each image. Every nonzero descent
coefficient has proper ambient Levi, so comparison eliminates its
term. Thus $U\subseteq\ker(I^E-I)$.

Write $T_z$ for the pullback on orbital classes induced by
$f(g)\mapsto f(zg)$. `Intertwines` asks for each $z$ for a translation
$T_w$ on the inducing Levi carrying class filters to class filters and
satisfying $c_jT_z=T_wc_j$. Pulling a geometric distribution back along
$T_w$ preserves the sum of the germ spaces by `germ_pullback`.
Consequently $T_z^*c_j^*\tau=c_j^*T_w^*\tau$ belongs to the same
image. Passing to the sum proves `inducedSpan_pullback`.

Finally suppose translation carries class filters on $M$ to class
filters as well. For an ordinary realization on `tests00` with
periodizable comparison classes, the integral at a geometric argument
$\gamma\in U$ has integrand
$$
   \omega(z)\,(I^E-I)(T_z^*\gamma)(f).
$$
It vanishes pointwise by the two inclusions. Thus
`cuspidal_of_properDescent` gives `IsCuspidalOn` for every specified
family of such arguments. The result does not construct the descent
diagrams for a reductive group or identify its induced distributions
with this sum.
