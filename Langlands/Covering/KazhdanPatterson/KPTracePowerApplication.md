# From matched powers to the finite trace identity

`TraceComponents` records the three ordinary local hypotheses used here
from `KPTraceComparisonStatement`. The representations are irreducible,
realize the selected components through the specified completion charts,
and have the given scalar characters. Admissibility is supplied separately.

`MatchedPowers.comparison` deduces `FiniteTraceIdentity` under spherical
orbital transfer, tensor realization, matched powers, and the stated
measure normalizations. In particular, the covering measure on the split
centre quotient must project to the ordinary norm-one Haar measure.

The proof chooses both cutoffs and the corrections outside the finite set
using `exists_cutoffs` and `RealizesTensor.exists_correctedPlaces`. The
scalar character of each component agrees with the local restriction of
the global character by `IsCuspidalRealizationLocalComponent.scalar_eq_place`.
This allows one choice of selected scales. `exists_kpTraceLinearWeight`
and `CorrectedPlaces.exists_weightFormula` now give the two common nonzero
normalizations. For the covering right action the proof chooses an
orthogonal family of irreducible subspaces spanning the discrete part.
At each outside place it uses Haar measure for the tame splitting and
chooses a uniformizer with generating standard cosets via
`exists_kpStandardGenerators`.

On the resulting central fibre, `CorrectedPlaces.lift_on_fiber` gives all
the outside lifts, while `MatchedPowers.finiteSum` supplies the weighted
sum for elliptic families. `FinitePowerSum.comparison` then supplies the
models and the full trace identity. This argument is internal to the
reduction of the spectral comparison and assumes the matched power families.
