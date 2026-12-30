# From primitive pairs to simultaneous generation

`Generation.reduction` proves `Generation.Reduction` of
`InductionGenerationInputs`. All six inputs are hypotheses of this theorem.
The proof constructs the family using one representative per primitive
twist class in each of finitely many charts.

## Comparing trace families

Suppose $g(ν)=c e_y(ν) f(t+rν)$, with dual height map $p$, and
$f(μ)=a e_z(μ) h(s+ℓμ)$, with dual height map $q$. Substitution gives
$$g(ν)=c a e_z(t) e_{y+pz}(ν) h(s+ℓt+ℓrν).$$
The maps $pq$ and $ℓr$ are dual by the two original duality equations.
This proves transitivity of `Pullback`.

Within a chart, let the inducing pair of $S$ belong to the twist class of
the pair of $T$, with equivalence $e$, twist $t$ and scalar $c$. Applying
$e$ to section values gives a linear equivalence from sections for $S$ at
$ν$ to sections for $T$ at $t+ν$. Indeed, the phase in the intertwining
relation combines with the inducing factor. The same identity verifies
covariance for the inverse map. Transport this equivalence to the two
compact pictures by their restriction equivalences. The right translation
formulas give ordinary equivariance. For the origin operator use the
twisted formula with group element and Levi element both equal to one.
Right action from the chart's twisted origin parametrizes all arguments,
and the height at one vanishes. Conjugating the first origin operator thus
gives $c$ times the second. `BaseChange.twistedDistribution_eq_of_equivalent`
and linearity in this operator give a `Pullback` with identity maps and
zero phase index.

## Uniform levels

Fix an ambient compact open subgroup $H$ and one chart, with compact
subgroup $K$ and Levi embedding $i$. The pairs $(m,k)$ satisfying
$k^{-1}i(m)k\in H$ form an open set containing $\{1\}\times K$.
The tube lemma supplies a neighborhood of one working for every $k\in K$.
Intersect it with the neighborhoods where the root has its value at one
and the twisted height vanishes. By van Dantzig this intersection contains
a compact open subgroup $J$ of the Levi. Every inducing factor on $J$
is one, independently of the imaginary parameter.

An ordinary equivalence to the induced representation carries any nonzero
$H$-fixed vector to a nonzero section fixed by right translation by $H$.
This section has a nonzero value at some $k\in K$. Otherwise covariance
would force vanishing on every Iwasawa product. The open nonzero locus
would then have measure zero by the chart's pushforward identity, contrary
to positivity of Haar measure there. For $m\in J$, the values at $k$ and
$i(m)k$ agree by right invariance. By left covariance the value at $k$
is a nonzero $J$-fixed vector of the inducing pair.

## Choice of representatives and descent

For a fixed chart the primitive twist classes form a small type. Each
irreducible pair has a nonzero vector, fixed by some compact open subgroup
by smoothness and van Dantzig. The class set therefore lies in the union,
over the small type of compact open subgroups, of the finite class sets
provided by `PrimitiveFiniteness`. Choose a small indexing type equivalent
to the class set, a primitive pair for each index, and its action by
`twistedInduction`. Injectivity of the index-to-class map gives finiteness
of indices visible at a prescribed Levi level. Each primitive pair belongs
to its own class by the zero twist, so equality of class sets suffices for
the comparison of trace families above.

`TemperedInduction` supplies an ambient pair at each parameter and an
ordinary equivalence for the level argument. Take the disjoint union of
these collections over the charts from `FiniteCharts`. Their common maximal
split torus still factors through each Levi. At each ambient level take
the finite union of the finite exceptional index sets at the corresponding
Levi levels.

For an arbitrary series first pass to a chart in the list using
`FiniteCharts`. This preserves inducing Lie dimension. If the new pair is
primitive, the trace comparison gives a pullback from the collection.
Otherwise its ordinary irreducibility and failure of primitivity give a
presentation from a smaller group. `InStages` produces an ambient series
with this smaller inducing dimension. Strong induction on the dimension
and transitivity of `Pullback` finish the argument. Each such pullback is
a scalar multiple of a generator of `inducedFamilySpan`, simultaneously
at every parameter. Evaluating at zero and using `IdentityInduction`
gives the pointwise conclusion for ordinary-irreducible pairs.
`IrreducibleSpan` extends it to every tempered twisted pair.
