# From weighted traces to the rational orbital quotient

`rationalApplicationReduction` derives `RationalApplicationStatement` from
the chamber, descent, vanishing, character, model, localization and
comparison statements in `WeightedPadic`. It uses the original source tests
and the quotient `(Weighted.sourceChart M).almost.Q` by the common kernel
of the almost compact regular orbital forms.

## Coordinates and choices

The theorem `rationalHeights` supplies `HasLatticeCoordinates` for the two
spaces. Together with the Haar probability from `Spectral.spectralMeasure`,
the final part of this condition gives a frame on each space. We can now
fix **any** Levi frame $S$. The integral span of the standard basis in
its dimension is a full lattice by definition. Using the same fact for
the ambient frame $A$, we take the dual pullback for `projectLinear` from
`RationalHeightsStatement`. This is the linear projection in coordinates
based at the image of the Levi origin. On the original height groups the
projection used for slicing remains the affine map
$p(y)=\texttt{Weighted.leviHeight}\ L.L\ y$.

## The two cases for the central character

Suppose the Levi character is admissible. `DescentGeometryStatement`
gives a single Euclidean chamber system with compatible descent geometry
for a collection of inducing orbits. For an arbitrary compatible system
use the orbits witnessing its compatibility. By `CentralVanishingStatement`
the ambient character is also admissible, so `RationalWeightedCharacterStatement`
gives the unique family $J$ for those chambers and its character laws.
`RationalModelStatement` gives a model on the span of the actual twisted
trace distributions for these orbits and verifies `SpectralInput`.

Otherwise `CentralVanishingStatement` makes the compact and almost compact
orbital quotients and the trace span subsingletons. It also identifies
`IsWeightedFamily` with equality to the zero family. The Fourier laws
for this family follow directly from the zero integral and the zero
series. In particular zero is a bound for every rapid decay estimate.

In this case `RationalChambersStatement` supplies a Euclidean system.
Every system is compatible with the empty orbit collection because the
empty family spans the zero trace space. `zeroModel` uses that same space,
the given trace vectors, the prescribed `withoutFixed` subspaces and zero
twists and transforms. The action identities hold since all vectors agree.
Central vanishing identifies the zero ordinary transform with each twisted
trace and gives separation on the compact quotient. Changing lattice
coordinates leaves its orbital forms unchanged. For finite support at a
level we take a Levi level of the zero test and the empty finite set.
Every linear functional on the trace span vanishes, so the zero compact
test realizes it at the very level supplied to the Paley–Wiener condition.
There are no descent series to choose. This proves the same spectral
hypotheses as in the admissible case. Every map into the almost compact
quotient is zero by pointwise equality.

## Identification of the solution

`fromModel` specializes the ambient equivariance law to the chosen dual
pullback. `RationalPhiStatement` then gives a unique linear map $\Phi$
on almost compact tests. The solution pairs $J$ with `rationalPhi`
selected by this uniqueness assertion. For every representative $\phi$
of $\Phi(f)$ its defining property is
\[
  \operatorname{tr}_\tau(\phi|_y)=c_{\tau,y}(f|_{p(y)}),
\]
where $c_{\tau,y}$ is `rationalCoefficient S.e S.σ J τ y`, the Fourier
coefficient of the family at the indicated Levi height.
On compact input the slice is the compact cutoff by the indicator of
$\{p(y)\}$. The multiplier formula evaluates this indicator at $p(y)$,
so the coefficient equals that of the whole compact test. The first two
clauses of `RationalPhiLaws` give both directions of the characterization
of the compact restriction. All the other localization and level laws
apply to the selected map, independently of the proof of unique existence.

`SpectrumComparisonStatement` applied to the same model and pullback
gives the small spectrum conditions, the equivalence of `Matches` with
equality to this compact restriction, and equality of every selected
`phi` with the restriction. Finally `solution_unique` identifies any
other pair by first using uniqueness of the weighted family and then
uniqueness for the trace identity with that family fixed. The other
fields are proofs. This transports the laws to every solution for the
fixed frame and chambers. We use this argument both in the universe of
the Euclidean system and in the given arbitrary chamber universe.
