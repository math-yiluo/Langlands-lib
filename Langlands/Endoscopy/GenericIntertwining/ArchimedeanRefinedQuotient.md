# Inducing a fixed quotient on the zero Levi

Let $S$ be a minimal refinement of $P$, let $M$ be the zero Levi of $P$,
and let $Q$ be the corresponding minimal pair in $M$. The representation
`innerDatum` of the zero Levi of $Q$ is the restriction of the inducing
datum $\delta$ for $S$ along `coverMRefinementInclusion` for the identity
cover. This uses the same Hilbert space and its original topology.

`LeviMap` packages a continuous surjective linear intertwiner from smooth
induction for $Q$ at a fixed parameter $\eta$ to smooth sections for the full
parabolic of $M$ with datum $\sigma$ and parameter zero. Both section spaces
use `coverInducedSectionTopology` for the cover of $M$ obtained from the
identity of the ambient group. The output section is determined by its
value at the identity.

For unitary $\delta$ and $\sigma$, `induce_nonempty` turns such a map into a
`Family` of continuous equivariant surjections from smooth normalized
induction for $S$ at `refinementParameter h η x` to that for $P$ at $x$.
The construction specializes the refined Levi induction maps of
`CoverSchwartzPreimagesLeviQuotient`. Evaluate the Levi map at the identity
to form $J$. Evaluation is continuous by the empty derivative word. Thus
$J$ admits a finite derivative bound. The covariance of a full parabolic
section turns equivariance of the Levi map into the transformation rule
for $J$. At $g$ the induced map applies $J$ to the inner section
$m\mapsto F(gm)$. This gives the comparison on $gM$ across parameters.
The comparison on the maximal compact follows from
`refinedLeviSectionQuotient_eq_on_compact`.

To get surjectivity, take normalized Haar measure on the maximal compact
of $M$ and use `inducedSectionEquivariantRightInverse` for the Levi map.
The right inverse gives the section required by
`refinedLeviCompactMap_surjective_of_leviSection`. For each target vector,
`surjective_of_compact` uses `flatTransport` to read its compact restriction
at zero. Lift this restriction by the surjective compact map and transport
a representative of the lift to the desired source exponent. The induced
map realizes the compact map there, so `ext_compact` proves equality with
the target vector.

Independently, `propagate` compares two inputs with possibly different
outer parameters. If their values agree at $g$, their inner sections agree
at $1$. Both have parameter $\eta$ and the same inner datum. Covariance
then gives equality at $gy$ for every $y$ in the inducing subgroup of $Q$.
