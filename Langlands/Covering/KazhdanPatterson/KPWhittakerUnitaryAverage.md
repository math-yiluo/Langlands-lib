# Whittaker functionals and unitary averages

`KPCompactAverageCompatibility D S T` says that on the adelic cover attached to
$D$, weighted right averages over compact subgroups above the standard compact
preserve the space $S$ and commute with $T$ on $S$. This quantifies over finite
Borel measures and continuous complex weights. It is the common part of
`kpCompactAverageEisensteinEvaluation` and `kpExceptionalResidueCompactAverage`
needed to pass from compact-finite factors to smooth factors.

`exists_borelWhittakerCoefficient_compact_test` extracts the integral argument
of `borelWhittakerCoefficient_eq_zero_of_finiteWeights`. Given a compatible
continuous Borel unipotent lift agreeing with the rational splitting, a continuous
additive character trivial on the field, and a continuous rationally invariant
function, form the Whittaker domain integral with values in continuous functions
on the compact subgroup. The domain lies in a compact set and has finite measure,
so the integrand is essentially separably valued and bounded. Evaluation at the
identity gives the original coefficient. Pairing with any continuous weight
commutes with integration by `weightCLM` and gives the coefficient of the average
when that average is continuous and rationally invariant.

`KPCompactAverageCompatibility.whittaker` applies this to the canonical unipotent
lift on a finite cover with continuous complex splittings over a totally imaginary
field. The image of each lifted unitary group is compact and projects into the
standard compact. The section property makes the map injective, so compactness
and Hausdorffness give a homeomorphism onto the image. Push forward the compact
matrix Haar measure and transport the weight by the inverse map. The integral
identity gives `KPUnitaryAverageEvaluation` for the Whittaker coefficient of $T f$
at the identity, assuming $T$ takes $S$ into continuous rationally invariant functions.

In positive rank `kpWhittakerUnitaryAverageEvaluation` applies this result to a
scalar meromorphic continuation of the Eisenstein series agreeing on the
convergence chamber, for inducing data satisfying the character and exponent
conditions. At each point of the common regular domain it uses
`kpContinuedEisensteinContinuity` and rational invariance by continuation. For
an exceptional residue it assumes continuity of the residue functions and
meromorphy of the normalizing root functions. Rational invariance follows by
taking the defining limit along the nontrivial residue filter.
