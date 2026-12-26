# Lifting the twisting automorphism

`Langlands.Stabilization.Conventions.integralPlaces` proves
`IntegralPlacesStatement`. See [IntegralPlaces](IntegralPlaces.md) for the
conventions for the origin and the initial set of places, and for the
sources (Arthur §3.3; Mœglin–Waldspurger I.1.1 and VI.1.1). The proof below
uses only the definitions of that module and general facts about group
schemes and their points from the Library.

## Pointed models and integral lifts

`pointed_model_iff` proves the first conjunct, for an arbitrary integral
domain $R$ with fraction field $k$ and an integral group model $M$ of local
finite presentation.

Suppose $A$ is a model of the twisted space with a section $s$ extending the
origin. On each test scheme $T$, let $e_T$ be the automorphism
`TwistedSpace.ad` of the group of points attached to the point $s_T$; it is
characterized by $s_T\cdot g=e_T(g)\,s_T$, the right action on the left and
the torsor action on the right. Pulling this identity back along $a:U\to T$,
using naturality of the right action (`right_natural`), compatibility of the
section with pullback and the injectivity of the orbit map of $s_U$, proves
$e_U(a^*g)=a^*e_T(g)$. `isoOfPoints` therefore assembles the $e_T$ into an
automorphism of the integral group scheme. Applying the generic chart to the
same identity, where $s$ has coordinate one (`chart_left`, `chart_right`),
gives that $e$ acts on generic points as $\delta$. The private lemma
`generic_comm_iff` turns this pointwise identity into the compatibility of
morphisms required in `IntegralModel.Iso`, by evaluating at the universal
point of the generic fibre; the private lemma `lift_of_origin` packages this
direction.

Conversely, `modelOfLift` takes the regular fppf torsor
`FppfTorsor.trivial M.group` and twists its right multiplication by the
given lift, via `TwistedSpace.ofAut`. The generic identification is the one
induced by the group model, `genericGroupValue`. Naturality of the base
change point equivalence (the private lemma `generic_natural`) gives
naturality of the chart, the chart is multiplicative, and the generic
compatibility of the lift gives equivariance for the right action. The
identity section extends the origin, since the chart sends the identity to
the identity.

## Comparison of the initial sets

For the second conjunct, the private lemma `subset_exceptional_iff` states
that the set `exceptional P` of a finite-place test $P$ is contained in $V$
exactly when $V$ contains every infinite place and every finite place
outside $V$ passes $P$. Since `allowed R` consists of the finite supersets of
$R$, unfolding `mwInitialSets`, `arthurGroupSets` and `mwRam` with this lemma
separates the test `groupUnramified` from `TwistingData.extra` at each
finite place outside $V$; the model condition `withModel` is carried along
unchanged.

At the identity twist, the forward implication forgets the twisted space
model. For the reverse implication, rewrite $\delta$ as the identity and
apply `modelOfLift` to the identity automorphism of the integral group
model, whose generic compatibility holds by `simp`.
