# Descent of the local invariant along z-extensions: the proof

`Langlands.Endoscopy.LocalDuality.reductiveInvariant` proves
[`ReductiveInvariantStatement`](ReductiveInvariant.md). Fix a nonarchimedean
local field $F$ with separable closure $K$. Write $x\mapsto f_*x$ for
`schemeH1Map` and $a\mapsto f_*a$ for `reductiveClassesMap`. Composites are written
$g\circ f$, which is `f ≫ g` in Lean. The proof applies
`CocenterInvariantStatement` to its five premises. For every connected reductive
$H$ with simply connected derived group, it obtains a unique cocenter invariant
of each class of $H^1(F,H)$, and classes with equal invariants coincide. The
source group of a `ZExtension` has these properties by the fields
`source_reductive` and `derived_simplyConnected` of `IsZExtension`.

The overall route is the descent in Kottwitz, *Stable trace formula: elliptic
singular terms*, Math. Ann. 275 (1986), Theorem 1.2, pp. 368–370. The steps
below use only the premises of the statement, so no assumption on the
characteristic is needed and arbitrary homomorphisms are allowed.

## Functoriality

- `schemeH1Map_comp` and `schemeH1Map_id` show that $g_*f_*x=(g\circ f)_*x$
  and $\mathrm{id}_*x=x$. Write $x$ as the class of a locally constant cocycle
  $z$. Both sides are the classes of the pointwise composite cocycles, and
  these agree definitionally.
- `reductiveClassesMap_map` shows that $g_*f_*a=(g\circ f)_*a$ on torsion
  coinvariants. The maps on the chosen presentations of the algebraic
  fundamental groups compose by the second clause of
  `Langlands.GroupScheme.AlgebraicFundamentalGroup.algebraicFundamentalGroupFunctor`
  (Kaletha–Prasad, Lemma 11.3.6). The torsion coinvariant maps are induced on
  quotients, so the equality is checked on representatives
  (`Representation.Coinvariants.induction_on`).

## Torus tests compose

`HasCocenterInvariant.map` is the following statement. Let $r:W\to H$ be a
homomorphism of connected reductive groups, and let $e$ be a cocenter
invariant of $c\in H^1(F,W)$. Then $r_*e$ is a cocenter invariant of $r_*c$.
Indeed, for a torus $T$, a homomorphism $q:H\to T$ and a normalized torus class
map $d$, the two composition laws turn the required test into
$(q\circ r)_*e=d((q\circ r)_*c)$ after `torusToReductive`. This equality is the
test of $e$ against $q\circ r$.

## Common refinement

`exists_refinement_invariant` is the following statement. Let $f:G\to H$ be a
homomorphism, $z$ a z-extension of $G$, $y\in H^1(F,z.H)$ with cocenter
invariant $b$, and $t$ a z-extension of $H$, $y'\in H^1(F,t.H)$ with cocenter
invariant $b'$. Suppose that $f_*z.p_*y=t.p_*y'$. Then there are a z-extension
$w$ of $G$ and an element $e$ such that
$$z.p_*b=w.p_*e,\qquad t.p_*b'=(f\circ w.p)_*e.$$
`ZExtensionRefinementStatement` supplies $w$, maps $r:w.H\to z.H$ and
$s:w.H\to t.H$ with $z.p\circ r=w.p$ and $t.p\circ s=f\circ w.p$, and a class
$c$ with $r_*c=y$ and $s_*c=y'$. Let $e$ be the cocenter invariant of $c$. By
the previous section, $r_*e$ is a cocenter invariant of $y$ and $s_*e$ is a
cocenter invariant of $y'$. Uniqueness gives $b=r_*e$ and $b'=s_*e$. The two
equalities follow from `reductiveClassesMap_map`.

## Assembly

Let $G$ be connected reductive.

- **Existence.** `ZExtensionLiftStatement`, applied with
  `RegularZExtensionStatement` to $x$ and $x$, gives a z-extension $z$ and a
  lift $y$ of $x$. Take the cocenter invariant $b$ of $y$; then $a=z.p_*b$ is
  related to $x$.
- **Independence of the lift.** Suppose two lifts $(z,y,b)$ and $(t,y',b')$
  satisfy $z.p_*y=t.p_*y'$. Apply the common refinement with $f=\mathrm{id}_G$,
  using `schemeH1Map_id` for its hypothesis. Then
  $\mathrm{id}_G\circ w.p=w.p$ gives $z.p_*b=t.p_*b'$. This is the uniqueness
  part of `∃!`.
- **Injectivity.** Suppose $x$ and $x'$ are both related to $a$. Lift them
  simultaneously to one z-extension $t$, as $u$ and $u'$, by
  `ZExtensionLiftStatement`. Let $c$ and $c'$ be their cocenter invariants. By
  independence of the lift, $t.p_*c=a=t.p_*c'$. Then `ZExtensionClassesStatement`
  (with `TorusFundamentalStatement`) gives $c=c'$. Separation in
  `CocenterInvariantStatement` gives $u=u'$, hence $x=x'$.
- **Naturality.** Let $f:G\to H$ be a homomorphism and suppose $(z,y,b)$ relates
  $x$ to $z.p_*b$. Lift $f_*x$ to a z-extension $t$ of $H$ as $y'$, with
  cocenter invariant $b'$. The common refinement gives
  $t.p_*b'=(f\circ w.p)_*e=f_*w.p_*e=f_*z.p_*b$. So $(t,y',b')$ relates $f_*x$
  to $f_*(z.p_*b)$.
- **Tori.** Let $T$ be a torus and $d$ a normalized torus class map. Lift
  $x\in H^1(F,T)$ to $y$ on a z-extension $z$ of $T$, and let $b$ be its
  cocenter invariant. The torus test of $b$ against the projection $z.p$ itself
  reads $z.p_*b=$ `torusToReductive` $(d(z.p_*y))$, and $z.p_*y=x$.

No identity law for `reductiveClassesMap` is used. The identity enters only
through $\mathrm{id}_G\circ w.p=w.p$ and `schemeH1Map_id`.
