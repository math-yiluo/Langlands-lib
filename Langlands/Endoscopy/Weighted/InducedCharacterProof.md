# The ordinary character of an induced Levi parameter

`inducedCharacter` proves [InducedCharacterStatement](InducedCharacter.md).
Fix an endoscopic regular parameter $b$ and put $p=E.\mathrm{image}(b)$.
Choose a regular toral representative $X$ of $b$. By `E.projects`, it
also represents $p$ in the ordinary quotient. `weylUnitCentralizer` and
`OrdinaryChart.nonempty` give a chart $A$ above $X$. The same argument
gives a chart above every representative of $b$. These results suffice
for chart existence without using the quasi-split assumption separately.

Write $K$ for the separable closure of $F$, and $T_A$ for the rational
centralizer torus in the chart. Write $A^*$ and $A_*$ for `A.characters`
and `A.cocharacters`, the two lattice identifications over $K$.
We construct a fixed dual point $\kappa_A$ by the formula
$$
\kappa_A(z)=\kappa(A_*^{-1}z), \qquad \kappa=E.\kappa.
$$
The desired function on the rational classes of the orbit of `U.y p`
is `A.character` applied to $\kappa_A$.

## Descent of the dual point

Two facts control the Weyl actions.

* Each element of $W_S$ lifts to a root datum automorphism fixing
  $\kappa$ (`lift_weyl`). Indeed, a generating reflection changes a
  cocharacter by a multiple of a coroot on which $\kappa$ is trivial.
  The lifts are closed under composition and inversion.
* If two lattice automorphisms $a,d$ satisfy $ad^{-1}\in W_M$ and
  $X(ax)=X(dx)$ for all characters $x$, then $a=d$ (`compare`).
  Transport $ad^{-1}$ to the pinned Levi by `weyl_image`. It fixes the
  regular point, so `weyl_eq_one_of_fixed` applies by invertibility of
  the Levi Weyl order and the unit discriminant (`free`).

For $g\in\mathrm{Gal}(K/F)$ let $r,s$ be the character actions of
$\rho,\sigma$ at $\pi(g)$. In the chart, `conjugateToralChart` gives
action $ws$ for $w\in W_M$, with $X(ws x)=g(X(x))$. Rationality of
$b$ gives $v\in W_S$ with $X(vr x)=g(X(x))$. Since $W_S\subseteq W_M$
and $rs^{-1}\in W_M$ by `E.weight_twist`, comparison gives $ws=vr$.
The lift of $v$ and the given action of $\rho$ both fix $\kappa$.
Thus the action in the chart has a lift fixing $\kappa$ (`chart_action`).
Applying this to $g^{-1}$ and moving the action across the perfect
lattice pairing gives $\kappa_A(gz)=\kappa_A(z)$ (`exists_fixed`).

## Changing charts and representatives

Let $B$ be any chart above another representative $Y$ of $b$. Both
tori represent the centralizer of `U.y p`, so there is an isomorphism
$f:T_B\to T_A$ over $F$ with $j_A\circ f=j_B$. Compare the two maps
from $T_{B,K}$ to the pinned torus, one from $B$ and the other from
$A$ after $f_K$. The conjugators give a normalizer element and hence
$w\in W_M$ satisfying
$$
f_K^* A^*(wx)=B^*(x).
$$
To identify its effect on the toral points, `read_tangent` pulls the
pinned tangent vector back through each conjugation square. Both lifts
in $T_{B,K}$ have the same image under $j_B$, the base extension of
`U.y p`. Injectivity on Lie kernels makes them equal. Evaluating the
displayed characters on this common tangent gives $X(wx)=Y(x)$
(`chart_change`).

Equality in the smaller quotient gives $v\in W_S$ with $X(vx)=Y(x)$.
Comparison forces $w=v$. Pairing the character identity with $z$ and
using the lift of $w$ fixing $\kappa$ now gives `kappa_change`,
$$
\kappa(B_*^{-1}z)=\kappa(A_*^{-1}(f_{K,*}z)).
$$
In particular the fixed dual pullback $\kappa_B$ supplied by
`torusDuality` takes $B_*y$ to $\kappa(y)$ on the entire lattice.

## Evaluation on rational classes

For each rational class $c$, the two invariants come from the same
transporter cocycle $g^{-1}\tau(g)$, with $g$ carrying the base point to
the chosen representative. The relation $j_A\circ f=j_B$ identifies
its values in the two presentations of the centralizer. Passing to
cohomology gives $f_*\operatorname{inv}_B(c)=\operatorname{inv}_A(c)$
(`map_invariant`).

`OrdinaryChart.character` evaluates the **inverse** dual point.
The pullback identity also holds for $\kappa_B^{-1},\kappa_A^{-1}$.
By `classWeight_eq` and the cup normalization in each chart, the two
weights are cup values for these points and the corresponding
invariants. `torusCupDescent` equates them for every $c$ (`character_eq`).
Furthermore $\kappa_B^{-1}(B_*y)=\kappa(y)^{-1}$, exactly `E.inverseValue`.
Together these equalities prove `Evaluates` in every such chart. This
establishes `E.IsCharacter` for the function constructed in $A$, and
`RootInduction.IsCharacter.unique` gives uniqueness.
