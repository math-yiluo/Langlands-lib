# A common finite rectangle for two weighted plane charts

`IsWeightedGramChart.planeMass_eq` compares the transported stabilizer
masses of two weighted charts with the same reference matrix chart and
row weights. The coefficient division algebra $D$ is finite dimensional
over $\mathbb Q$ with an involution $\theta$ of the second kind. The common
summand has a nonempty finite index set. Its diagonal entries agree and
are fixed by $\theta$. Those entries and both plane parameters $b,b'$
belong to one $\theta$-stable order in $D$. The distinguished entries
in the two charts satisfy $b+\theta(b)=d(\mathrm{none})$ and
$b'+\theta(b')=d'(\mathrm{none})$. On the line side the real Haar
measures have the same ball normalization for a common skew basis, and
the finite Haar measures agree at cofinally many levels of a stable order
in the matrix algebra.

`IsPlaneComparisonLevel` records the simultaneous conditions for the
plane subgroup, scalar level $N$, matrix level $M$ and parameter match.
By `exists_planeGramLattice_bounds` there are positive integers $l,m$
for which $m\mid N$ and $M=Nl$ give the two block bounds. The parameters
are symmetric by their definition, and they are nonzero since their
traces are units. Thus they are units in $D$. For this second-kind
involution and these symmetric units, `exists_planeLevelMatch` gives a
positive integer $L$ such that every nonzero multiple $N$ of $L$ is
divisible by four and matches the parameters. Choose a nonzero level
$M=lmLs$ by the line-level hypothesis and take $N=mLs$. This produces
all the conditions at once.

The finite subgroup is compact open by `HermitianPlaneCompact`. Choose
one normalized plane family and the same real and finite ambient Haar
measures for both charts. Apply `IsWeightedGramChart.congruenceTubeMass`
twice with the common inverse diagonal. The line factors of the two
finite weights agree by choice of $M$. The orbit factors agree by
`IsNormalizedPlaneFamily.orbit_mass_eq_of_match`, using compactness of
the second orbit for measurability. The real parameter measure is regular
by local finiteness on its sigma-compact metrizable space. The observations
and sections coincide, so `HasPositiveTubeMass.eq` gives the claimed
mass identity.
