# Opposite positions of two packet parabolics

`OrderedPositionsStatement` is an internal reduction for the comparison
of intertwining operators in AGIKMS, §6.5. It uses `OrderedSectionsStatement`
to change parabolic coordinates and `OrderedCoefficientsStatement` to
pass from families of normalized operators to regularity of self-maps.

Let $E$ realize $G$ as a group of rational points. A `Position` places
two parabolic models $A$ and $B$ over one pair of opposite parabolics
of $E$. The chart for $A$ uses $e:G\simeq H$ and the Levi identification
obtained by following $m$ with $k:L\simeq M$. The chart for $B$ uses
the identity on $G$ and $m$ on the Levi. The coefficients are finite
length representations $Y$ of $M$ and $\tau$ of $L$. The signed Aubert
class relation is assumed for $k^*Y$ and $\tau$.

In the case singled out by `one`, assume both self-maps are bijective
and `Position.Analytic` holds for the given opposite-induction comparison.
Here `original` and `opposite` are the normalized maps followed by the
chart identifications at the translated coefficients. They stop before
the Levi extensions. Choose section comparisons and dual identifications
on both the initial and the translated Levi coefficients. For either
choice of finite length witnesses on the two induced spaces, `VariesOn`
compares the dual of `original`, in these coordinates, with `opposite`.
They must extend to regular families for common source and target
actions, simultaneously irreducible at parameters accumulating at zero
as in `OrderedCoefficients.Varies`. The section comparisons themselves
give the finite length witnesses.

The conclusion gives finite length of both inductions and
`OrderedConnected.Models` for the pullback of the first and the second.
When `one` holds these models satisfy `Models.Regular` for the actual
self-maps. The proposition leaves the placement of the parabolics,
the signed relation and the one-block analytic hypotheses as inputs.
