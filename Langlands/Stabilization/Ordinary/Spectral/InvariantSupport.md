# Lower bounds along transfer and sums over nonnegative radii

Arthur, *A stable trace formula I*, p. 101, shifts a radius by the norm of
the imaginary part of the differential of the auxiliary character.
Proposition 10.5 on p. 142 sums the recursively defined distributions of
(10.14)–(10.15) over nonnegative radii. Reindexing by a positive shift
omits smaller target radii. `InvariantInduction.Diagram.correction` records
the total omitted contribution.

`Image i δ x` means that successive transfers by the chosen representatives
have produced test `x` at site `i`, with total shift `δ`. The starting test
and site are arbitrary. `Supported` requires the ordinary invariant form
on this particular test to vanish below `δ`. This is a sufficient
hypothesis for the summation argument. A stronger criterion `Bounds`
requires sitewise lower bounds on the ordinary radii which increase by
at least the shift on every link. Induction on `Image` then bounds `δ` by
the lower bound at the last site, so `InvariantTuple.atRadius_zero` applies.
For zero shifts the nonnegativity of ordinary radii suffices.

`Supported.residual_zero` propagates the vanishing through the recursion
by induction on the group rank used by the diagram. At a proper datum
with shift $d$, the next test has total shift $\delta+d$ and the next
radius is $t+d<\delta+d$. Applying this to one transfer from the initial
test kills each summand in the correction. The sum identities in
`InvariantInduction` now give `hasSum_proper`, `hasSum_stable` and
`hasSum_endoscopic` for nonnegative radii. Uniqueness of sums passes
vanishing on the unstable subspace and equality with the ordinary form
from every nonnegative radius to the respective full forms.

These deductions assume the specified diagram and support condition.
They do not establish the support condition for general auxiliary
characters or the multiplier estimate (3.3).
