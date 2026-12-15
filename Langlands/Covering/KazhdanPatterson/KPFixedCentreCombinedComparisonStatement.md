# A single comparison for the fixed-centre global lift

`KPFixedCentreCombinedComparisonStatement` is a sufficient spectral input
for the fixed-centre version of the argument of Flicker–Kazhdan (1986),
§§20 and 28. It uses the arithmetic and topological data of
`KPFixedCentreIrreducibleMeticGlobalLiftStatement`, bundled in
`KPTraceCoverData`. In particular it keeps the irreducibility condition on
the metic witnesses, the three distinguished places with supercuspidality
at the first, the assumptions at infinity, the nonzero finite invariant
measure and the compatible full central character $\Omega$.

Fix any local splittings and a near spectrum with its local models for the
first two distinguished places. This spectrum spans the competitors in the
$\Omega$ sector lifting at almost all finite places and satisfying the two
auxiliary ellipticity conditions. The extra source models lift to the
specified cuspidal components with central action prescribed by $\Omega$.
The assertion asks for local Haar measures giving `HasCombinedRayComparison`.
This includes both the normalized eventual product identity with tests over
regular powers (elliptic at the auxiliary places) and finite local slices
with the other tests fixed. The moving place uses normalized contracting
double cosets. These requirements are internal to this reduction. The
finiteness assertion with one place unrestricted does not follow formally
from a bound with every level fixed.

`KPFixedCentreCombinedComparisonStatement.globalLift` proves the implication
to the fixed-centre lift assuming this comparison and
`KPIrreducibleMeticLocalComponentLiftStatement`. The proof uses local
existence, character support and integrability to obtain targets for the
prescribed centre. Choose twisted splittings and construct a common near
spectrum and models. The comparison supplies the measures. The ordinary
witnesses at the first two places provide discrete series there, and
compatibility gives unitarity of $\Omega$. `nearRay_of_combined` therefore
selects the auxiliary rows, and `globalLift_of_nearRay` gives the required
existence and uniqueness. Both inputs to this implication remain hypotheses.
