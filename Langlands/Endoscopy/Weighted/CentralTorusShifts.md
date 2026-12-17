# Central shifts from a split torus

`CentralTorusShifts` gives a group-scheme criterion for the two linear hypotheses
`ShiftWeights` and `ShiftRepresentatives` in `ShiftCentralizer`. It models
translation by $A_{\tilde M}$ in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), II.4.8, p. 309. The geometric input comes from
I.3.1(9)–(10), pp. 55–56. There $\tilde M$ consists of the twisted elements
fixing $A_{\tilde M}$ pointwise, and $M=Z_G(A_{\tilde M})$. The comparison
with the geometric class of a stable semisimple part is as in II.2.6, pp. 267–268.
The criterion and its use of character coordinates are derived here.

## Data

Let $F$ be a field with a topology, $F\hookrightarrow K$ a field embedding,
$G$ an affine group scheme over $K$, and $M$ a subgroup functor. For a finite
coordinate set $I$ write $A=(F^\times)^I$. Fix a family $y(c)$ of automorphisms
of $G$ indexed by a type $C$, a second family $z(a)$ for $a\in A$, a finite
set $S\subseteq\mathbb Z^I$, and translations $\sigma(a,c)\in C$. In the
application $y(c)$ acts by the chosen twisted representative and $\sigma$
already incorporates the map to the endoscopic torus.

The predicate requires the following data and identities.

* A split torus $T$ over $K$ maps by $i$ to $G$ with $Z_G(i)=M$ as subgroup
  functors. Each $y(c)$ satisfies $y(c)\circ i=i$.
* An additive isomorphism $d:X^*(T)\simeq\mathbb Z^I$ sends every nonzero
  character with nonzero adjoint weight space into $S$. For each $a$ there
  is a section $t(a)\in T(K)$ such that $z(a)$ is conjugation by $i(t(a))$.
  For every character $\chi$, the value $\chi(t(a))$ in $K$ is the image
  of $\prod_{j\in I}a_j^{d(\chi)_j}$.
* For each $c$ and all $a$ sufficiently near $1$, there is a group-scheme
  automorphism $e$ preserving $M$ by inverse image and satisfying
  $e\circ y(\sigma(a,c))=z(a)\circ y(c)\circ e$.

The choice of geometric representatives, their comparison under translation,
and the realization of the split torus in the given coordinates are inputs.
The criterion allows any change of representative satisfying the displayed
conditions, including a change by conjugation in the Levi.

## Deductions

For $G$ locally of finite type, `CentralTorusShifts.shiftWeights` uses
`isInternal_weightSpace_of_isSplitTorus` to project the Lie algebra onto the
summands of the adjoint action. For exponent $\alpha$ the projection has
target the weight $d^{-1}(\alpha)$, included back into the Lie algebra.
If the projections for $S$ vanish on $X$, every nonzero character has zero
component in $X$. Indeed, a character with nonzero space occurs in the given
set of coordinates, and the other spaces contribute zero. Uniqueness of
components puts $X$ in the zero weight space.
`Lie.mem_torusCentralizer_of_mem_weightSpace_zero` then places the dual-number
point in $Z_G(i)$, as required for membership in the tangent submodule of $M$.

Functoriality of weights under $y(c)$ and $y(c)\circ i=i$ show that its
differential preserves each summand. It commutes with each projection because
the two composites agree on every summand. `Lie.targetMapLinear_innerIso`
identifies the differential of $z(a)$ with the adjoint action. Evaluating the
weight equation on the section $t(a)$ gives the scalar on each summand, hence
on its projection.

`CentralTorusShifts.shiftRepresentatives` takes the differential of $e$.
The tangent submodule of the inverse image of $M$ is the inverse image of
the tangent submodule. Differentiating the displayed identity of composites
gives the required intertwining identity.
