# Reading a central action from one Cartan coefficient

`DiscreteOccurrence` couples a discrete series modulo the split component
with a genuine character $\eta$ of a Cartan ρ-cover. It requires a regular
character function $\Theta$ whose Weyl numerator $\Delta\Theta$ has a
nonzero coefficient at $\eta$ in the sense of `IsRhoCoverCoefficient`.
This is the coefficient used in `DiscreteSeriesCartanCharacterStatement`.
The Cartan need not lie in the identity component of the norm-one group.

Suppose `IsConnectedRealPoints` holds, the Cartan is θ-stable, and the
positive system is a Cartan positive system. Let $z$ be a Cartan element
central in $⁰G$ and let $y=(z,1)$ be its canonical lift.
`scalar_of_coefficient` shows that if
$\Theta(zg)=b\Theta(g)$ at the projections of regular cover points, then
$b=\eta(y)$ for each continuous character with nonzero coefficient.
Indeed, the coefficient of $\eta$ for the function $b\Theta$ is $cb$,
where $c$ is its coefficient for $\Theta$. Translating the expansion by
$y$ gives the coefficient $c\eta(y)$ for the same function. Here
`centralLift_mul_mem_rhoCoverRegularSet` and `weylDenominator_centralLift_mul`
ensure the domain and denominator agree. The uniqueness theorem
`eq_of_isRhoCoverCoefficient` from `CartanCoefficientSum` gives the equality
after cancelling $c$.

`DiscreteOccurrence.action` obtains the scalar action on every vector of
the representation. The split component acts by scalars, so the restriction
to $⁰G$ stays irreducible by `isIrreducible_restrict_zeroGroup`. It is
unitary by discrete series. The unitary commutant theorem supplies a scalar
for $z$. Centrality also holds in $G$ by `mem_center_of_mem_center_zeroGroup`.
Use `regularCharacterFunction_mul_of_mem_center` to obtain covariance at
regular points, then apply the coefficient calculation. The scalar is
therefore `rhoCoverCentralCharacter` at $z$, including when $z$ has no
Cartan logarithm. No assertion of existence or packet membership is needed
for this implication.
