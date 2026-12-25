# Proof of the ordinary Shalika laws

`ordinaryShalikaLaws` proves `OrdinaryShalikaLaws` from the module
`Langlands.Stabilization.Local.Weighted.GermsStatement`. That statement is the
linear formulation of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.2.1, p. 260, together with the finite union
assertion of II.2.2, p. 261. All pairings are the evaluation of the dual
`Dist A` of the orbital test quotient `A.Q` on tests, in the fixed Haar
coordinates of the module `Langlands.Stabilization.Local.Weighted.Germs`.
The proof uses finite sums of dual annihilators and two results of the module
`Langlands.Endoscopy.Weighted.OrbitalGermProof`: `eventually_eq_of_geometricAt`
and `regularLift`.

Throughout, $C$ is a finite set of classes, $L$ is `regularNear A p C` and $N$
is `nearClasses A p C`. The four conjuncts of the statement are proved in
order.

## Local duality on a finite union

`geometricAt_regularNear` proves `geometricAt A L = supportedOn A p C`. The
neighborhood filter of the finite set $C$ is the supremum of the neighborhood
filters of its points, and `comap` commutes with suprema. Hence a test vanishes
on regular evaluations near $C$ exactly when it does so near every point of
$C$, so the vanishing space for $L$ is the intersection of the vanishing spaces
of the filters `classFilter p c`, $c\in C$. The dual annihilator of a finite
intersection of subspaces is the sum of their dual annihilators
(`Subspace.dualAnnihilator_iInf_eq`). That sum is `supportedOn A p C` by
definition.

## The neighborhood criterion

`supportedOn_mono` shows that `supportedOn A p U` grows with $U$: each summand
for a class of $U$ is a summand for any larger set. For a monotone function the
sets of a `Filter.lift'` are those containing an image of a member of the
filter (`Filter.mem_lift'_sets`). This gives `mem_nearClasses`: a set $S$ of
distributions belongs to $N$ exactly when it contains `supportedOn A p U` for
some neighborhood $U$ of $C$.

## The ordinary projection represents the germ

`eventually_zero_of_vanishing` shows: if a test $f$ lies in the vanishing space
of $L$, then $\delta(f)=0$ for $\delta$ near $C$ in the sense of $N$. Choose an
open neighborhood $W$ of $C$ such that the regular evaluations at indices over
$W$ vanish on $f$. For each class $c\in W$ this open set is a neighborhood of
$c$, so $f$ lies in the vanishing space of `classFilter p c`. Every
distribution in the local dual at $c$ thus vanishes on $f$. So the kernel of
evaluation at $f$ contains every summand of `supportedOn A p W` and hence the
whole sum, and $W$ witnesses the criterion above.

`shalikaProjection_represents` proves `ShalikaRepresentative A p C
(shalikaProjection A p C)`. Write $q$ for the quotient map onto the local test
quotient and $s$ for the chosen linear section, so that the projection is the
transpose of $s q$. Its range annihilates the kernel of $q$, because $s q$
vanishes on that kernel; this is the range condition. For each test $f$ the
difference $s q f - f$ lies in the kernel of $q$, which is the vanishing space
of $L$. By `eventually_zero_of_vanishing`, $\delta(s q f)=\delta(f)$ for
$\delta$ near $C$, which is the testwise equation.

## Uniqueness of the germ

Assume now that the local test quotient `LocalTests A L` is finite
dimensional. `ShalikaRepresentative.germ_eq` shows that two Shalika
representatives $g$ and $g'$ have the same germ. For each test $f$ the two
testwise equations give $g\delta(f)=\delta(f)=g'\delta(f)$ for $\delta$ near
$C$. Both families $g\delta$ and $g'\delta$ take values in the local dual at
$L$. The theorem `eventually_eq_of_geometricAt`, which lifts a finite basis of
the local test quotient, turns the testwise agreement into the eventual
equality $g\delta=g'\delta$. That is the equality of the two `Filter.Germ`
values, hence of the linear germs. For a linear germ $G$, if $G$ is ordinary
Shalika with representative $g$, then $G$ is the germ of $g$, which equals the
germ of the ordinary projection, that is `ordinaryShalika A p C`.
Conversely `ordinaryShalika A p C` is ordinary Shalika with the ordinary
projection as representative.

## Regular germs and lifting

`regularSpan_supportedOn` shows that the span of the regular evaluations at
indices over a set $U$ of classes lies in `supportedOn A p U`. A regular
evaluation at index $i$ annihilates every test that vanishes near the class
$p(i)$, so it belongs to the local dual at $p(i)$. Combined with the criterion
above, this gives `regular_tendsto_nearClasses`: the evaluation map tends to
$N$ along $L$. Restricting the testwise equation of a Shalika representative
along this limit gives the regular germ condition `IsGerm A L`
(`ShalikaRepresentative.isGerm`).

For the lifting, let $V$ detect the local quotient, $S\in N$, $U\in L$ and
$\tau$ in `supportedOn A p C`. The criterion gives a neighborhood $W$ of $C$
with `supportedOn A p W` contained in $S$. The set $U\cap p^{-1}(W)$ belongs to
$L$. By the first conjunct, $\tau$ lies in the local dual at $L$. The second
part of `regularLift`, applied to the regular germ $g$, the detecting set $V$
and this set, gives $\gamma$ in the span of the regular evaluations over
$(U\cap p^{-1}(W))\cap V$ with $g\gamma=\tau$. Monotonicity of spans places
$\gamma$ in the span over $U\cap V$, and in the span over $p^{-1}(W)$, hence in
`supportedOn A p W` and so in $S$.
