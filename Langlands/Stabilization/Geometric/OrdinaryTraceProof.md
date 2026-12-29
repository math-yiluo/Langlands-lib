# Construction of the full geometric trace from realized transfers

`ordinaryTrace` proves `OrdinaryTraceStatement` at one setting $i$ of a
fixed solution $U$ of the ordinary recursion. It implements (10.1)–(10.2)
and the evaluation of (10.6) immediately after (10.7) in J. Arthur,
*A stable trace formula I. General expansions*, §10, pp. 131–132.
The invariant linear form $I$ and the traces $B_e$ on the immediate
quasi-split auxiliary groups are given.

## Transfer to the stable quotient

`maps_of_realized` uses `GeometricSetting.Realized` to replace the
setting and its proper transfers together by their realization. For each
proper datum $e$, write $q_e$ for the quotient map on its test space
modulo the stably null subspace $N_e$. Choose a linear right inverse $s_e$ of the
surjective source restriction $r_e$. With $p_e$ the linear map
`Compatible.pull` into the quotient, take $t_e=p_e\circ s_e$.

Suppose $g$ matches $f$. By `RealizedTransfer.Match` there are lifts
$a,b$ with $r_e(a)=f$, with $b$ a transfer of $a$, and with
$g-\operatorname{tgt}_e(b)\in N_e$. Thus
$$
 t_e(f)=p_e(s_e(f))=p_e(a)=q_e(\operatorname{tgt}_e(b))=q_e(g).
$$
The middle equalities use `Compatible.pull_eq` on lifts with the same
source restriction and `Compatible.pull_match` on the given transfer.

## Existence and uniqueness

If the smaller full residuals are stable, factor each one through the
corresponding quotient by `Submodule.liftQ`. These maps together with
the transfers and the prescribed invariant form give a trace at the
current setting satisfying `B.Step I T`. For uniqueness, evaluate two
systems of transfers on any source test. A matching test exists by
`ordinaryRecursion`, so the two values coincide. The smaller forms on
the quotients agree because their pullbacks agree on every test and
each $q_e$ is surjective. Conversely, `geometricTrace` gives vanishing
of `T.lowerValue` on $N_e$. The step identifies that value with the
full residual $S_e$ of $B_e$, proving `B.Stable`.

## Evaluation and orbital subtraction

For any trace satisfying the step, `geometricTrace` gives
$I^{\mathcal E}=I$ when $G$ is quasi-split. On every matching family
$(g_e)_e$, replace the lower evaluations in the proper sum by $S_e$ to get
$$
 I^{\mathcal E}(f)=\sum_e\iota(G,G'_e)S_e(g_e)+\epsilon(G)S^G(f).
$$
Terms multiplied by $\epsilon(G)$ occur only for quasi-split $G$.

`ordinaryRecursion` supplies orbital support for the solution $U$ and
the matching laws. With these, the subtraction in `geometricTrace`
gives a sum whose summands use `lowerForm orbital` for the orbital
part. Now assume `Nonempty U.Levels` and, separately,
`U.StableBelow i orbital`. By `auxiliaryResiduals` each such lower form equals the
entire smaller orbital residual $S_{e,\mathrm{orb}}$. This applies to
every $g_e$ since the orbital test submodule is the whole space.
Substitution in the same finite sum gives
$$
 (I^{\mathcal E}-I^{\mathcal E}_{\mathrm{orb}})(f)
 -\epsilon(G)(S^G-S^G_{\mathrm{orb}})(f)
 =\sum_e\iota(G,G'_e)(S_e-S_{e,\mathrm{orb}})(g_e).
$$
This step uses no stability of the residual on the current group.
