# Proof of the finite-height extension criterion

The theorem `equivariantLaws` proves `EquivariantLaws` from the module
`EquivariantStatement`: the quotient recursion of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.6
(pp. 197–198), on compact orbital classes, and a criterion for its
extension to almost compact orbital classes. The inclusion of the common
kernel of the compact orbital forms in the kernel of the weighted
difference is a hypothesis of the statement. The proof uses only linear
algebra on the two quotients of `OrbitalChart`.

Notation: $\Delta_\gamma$ is `weightedDifference J φ I γ`, $T_\gamma$ is
`equivariantWeighted O J φ I h γ`, $[f]$ is the compact class
`O.compact.classOf f`, $\iota$ is `O.ofCompact`, $c_y$ is the compact
component `O.component y`, $\chi_y$ is the point cutoff
`D.compactCut (HeightChart.point y)` and $s_y$ is the slice `D.slice y`.

## The recursion and its empty-sum case

$T_\gamma$ is the map induced by $\Delta_\gamma$ on the compact quotient,
so $T_\gamma[f]=\Delta_\gamma f$. Unfolding `weightedDifference` gives
$T_\gamma[f]=J_\gamma f-\sum_l I_l(\gamma)(\varphi_l f)$. When the index
type $\Lambda$ is empty, the sum is empty and $T_\gamma[f]=J_\gamma f$.

## Cutoffs and slices

The point function at $y$ takes the value $1$ at $y$ and $0$ elsewhere, so
a pointwise computation gives $\chi_y(s_z f)=s_y f$ if $y=z$ and
$\chi_y(s_z f)=0$ otherwise. Hence for a finite set $S$ and $y\in S$,
$\chi_y\bigl(\sum_{z\in S}s_z f\bigr)=s_y f$. Since $c_y(\iota[f])$ is by
definition $[\chi_y f]$, every almost compact class $x$ and every $y\in S$
satisfy
$$c_y\Bigl(\iota\sum_{z\in S}c_z x\Bigr)=c_y x.$$

## Functionals with finite height dependence

`FiniteComponents O U` says that $U$ vanishes on every class whose
components at the heights of a finite set vanish. The lemmas
`FiniteComponents.add` and `FiniteComponents.smul` show that this property
is preserved by sums (take the union of the two sets) and by scalar
multiples (keep the set).

If $U$ vanishes on the classes whose components in $S$ vanish, then
$U x=U\bigl(\iota\sum_{y\in S}c_y x\bigr)$, because by the display above
the difference of the two arguments has zero components in $S$.
`FiniteComponents.ext` follows: if $U$ and $U'$ have finite sets $S$ and
$S'$ and agree after composition with $\iota$, apply this to both with
the set $S\cup S'$; the two right sides are values on included compact
classes, where $U$ and $U'$ agree.

## Extension along a finite set

Let $T$ be a functional on compact classes and $S$ a finite set such that
$T[f]=0$ whenever $\chi_y f=0$ for every $y\in S$. Put
$E=T\circ\sum_{y\in S}c_y$. Then $E$ vanishes on every class whose
components in $S$ vanish, so it has finite height dependence. For a
compact test $f$, $E(\iota[f])=T\bigl[\sum_{y\in S}s_y f\bigr]$, where
$f$ is viewed as an almost compact test, and $\chi_y$ maps the difference
$\sum_{z\in S}s_z f-f$ to $0$ for every $y\in S$. So $E(\iota[f])=T[f]$,
that is, $E\circ\iota=T$.

## The criterion and the cutoff formula

Suppose that every $\Delta_\gamma$ depends on finitely many heights, and
choose a finite set $S_\gamma$ for each $\gamma$. Since
$T_\gamma[f]=\Delta_\gamma f$, the construction above applies to
$T_\gamma$ and $S_\gamma$ and gives
$U(\gamma)=T_\gamma\circ\sum_{y\in S_\gamma}c_y$, with finite height
dependence and $U(\gamma)\circ\iota=T_\gamma$. The chosen sets depend on
$\gamma$, so linearity in $\gamma$ is proved by uniqueness:
$U(\gamma+\gamma')$ and $U(\gamma)+U(\gamma')$ both have finite height
dependence and both restrict to $T_{\gamma+\gamma'}=T_\gamma+T_{\gamma'}$,
so `FiniteComponents.ext` makes them equal; scalar multiples are
treated in the same way. Any other extension $U'$ agrees with $U$ at each
$\gamma$ by `FiniteComponents.ext`, which gives uniqueness.

Conversely, let $U$ satisfy `ExtendsWeighted O T U` and let $S$ be a
finite set for $U(\gamma)$. If $\chi_y f=0$ for every $y\in S$, then
$c_y(\iota[f])=[\chi_y f]=0$ for these $y$, so
$\Delta_\gamma f=T_\gamma[f]=U(\gamma)(\iota[f])=0$. This direction uses
only the existence of an extension.

Finally let $U$ satisfy `ExtendsWeighted O T U` and let $S$ be a finite set
of heights controlling $\Delta_\gamma$. The construction above gives
$E=T_\gamma\circ\sum_{y\in S}c_y$ with finite height dependence and
$E\circ\iota=T_\gamma$, so `FiniteComponents.ext` gives $U(\gamma)=E$.
Evaluating at $x$ gives $U(\gamma)(x)=T_\gamma\bigl(\sum_{y\in S}c_y x\bigr)$.
