# Proof of the ordinary Whittaker filtration

`ordinaryFiltration` proves `OrdinaryFiltrationStatement` at arbitrary
universes of the group and the algebra.

Use `adaptedLattice` for \(d,q\). It supplies the lattice \(L\), the
annihilator identity at every scale and the character test modulo
\(\ker d\) for the bracket. Apply `chartContraction` to \(L\), obtaining
the powers \(t_n=s^n\) and a compact set \(S\) controlling the next
positive subgroup in the current coordinates.

The kernel of \(y\mapsto\psi(\beta(-x,y))\) is a neighborhood of zero by
local constancy. Multiplication of the argument by \(t_n^2\) cancels
the inverse square in `inversePhase`, so this one neighborhood controls
the errors at every scale. The inverse phase is trivial when \(qy=0\).
By `TwistedLattice.shrink` the scaled lattice eventually lies in the
neighborhood on which both subgroup tests and the character identity
hold. Apply `exponentialCoordinates` there, using the bracket test above.
This gives open subgroups with `WhittakerCoordinates` whose enlarged
coordinate subgroups contain \(t_n S\).

Choose a sequence of these open subgroups, extending it arbitrarily over
the initial indices. The chart image description allows the contraction
result to give exhaustion, shrinkage of the opposite factors and both
monotonicity assertions. Its bound by \(t_n S\) lifts the next positive
factor into the enlarged coordinate subgroup. Finally the subgroups are
conjugated images of \(t_nL\), which is compact open and eventually
inside the volume neighborhood. This proves the required volume identity.
Apply `whittakerFiltration` with the given orbit patch.
