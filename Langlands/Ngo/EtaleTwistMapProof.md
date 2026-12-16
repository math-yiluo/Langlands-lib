# Descent of equivariant morphisms between étale twists

`Langlands.Ngo.twistMap` proves `TwistMapStatement`. Let $B$ and $C$ be
supplied twists of $Y$ and $Z$ by the same right étale torsor $\rho$ for a
discrete group $D$. Every equivariant $X$-morphism $p:Y\to Z$ induces a
unique $X$-morphism $q:B\to C$ satisfying
$$
q([s,y])=[s,p(y)]
$$
for every test scheme over $X$, frame $s$ and point $y$ on that test. No
affineness, finiteness of $D$ or connectedness hypothesis is needed. The
existence of twists themselves is a separate question.

This is the general descent argument behind the twisting of the Chevalley
morphism and the Kostant section in Ngô Bảo Châu, *Le lemme fondamental pour
les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.3.3, p. 11,
including (1.3.4). The proof uses the chart description of `TwistedSpace`.

## Independence of the frame

For $x:T\to B$, `mapInFrame` applies the inverse source chart to $x$,
composes with $p$, and uses the target chart. Given frames $s,t$ on $T$,
simple transitivity gives a locally constant function $d:T\to D$ such
that $s=t\cdot d$. For each $z\in T$, the fibre of $d$ over $d(z)$ is an
open neighbourhood of $z$. By `mapInFrame_natural` and `restrict_act`,
the two formulas restrict there to formulas in frames differing by the
constant $d(z)$. Equivariance then identifies them by `mapInFrame_change`.
`Scheme.hom_ext_of_forall` gives equality on $T$, proving
`TwistedSpace.mapInFrame_eq`.

## Gluing and uniqueness

Take the sieve of arrows $x:T\to B$ for which $\rho$ has a section on
$T$. Restriction of sections makes this a sieve. Pulling the torsor back
to $B$ gives an étale cover with a section on each member, so the sieve
covers $B$ in the big étale site over $X$.

Choose a frame on each domain and assign to $x$ the corresponding value
of `mapInFrame`. Independence lets us compute the value on a composite
using the restricted frame, so naturality makes this a matching family.
The étale topology is subcanonical by comparison with the pro-étale
topology, and subcanonicity passes to the slice. Thus the presheaf
represented by $C$ gives a unique amalgamation $q:B\to C$.

Evaluating the amalgamation on $x=[s,y]$ gives the chart formula.
Conversely, apply that formula to the inverse source chart of any $x$
in the sieve. It forces every morphism satisfying the formula to
amalgamate the same family, which proves uniqueness.
