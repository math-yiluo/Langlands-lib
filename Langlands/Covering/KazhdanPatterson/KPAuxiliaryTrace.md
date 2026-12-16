# Nonvanishing auxiliary supercuspidal traces

`kpAuxiliaryTrace` proves `KPAuxiliaryTraceStatement`. Over a
characteristic zero nonarchimedean local field, any linear test satisfying
`IsKPAuxiliarySelector n f` detects an irreducible smooth supercuspidal
representation of the given positive rank. The representation is
square-integrable modulo the centre. Its scalar character is unitary, has
open kernel and is trivial on $\mu_n$. The same representation has nonzero
trace on $f$ for every Haar measure. In particular this applies to the
linear test furnished by `kpAffineComparisonPair`.

## Proof

At a point where $f$ takes value one, the selector property gives regular
ellipticity and nonvanishing of the orbital integral. Apply
`orbitalMeasureExistence` for the identity extension to supply compatible
measures there. The contrapositive of the ordinary tempered density theorem
`BaseChange.orbitalIntegral_eq_zero_of_temperedTraces` gives an irreducible
admissible tempered representation with nonzero trace.

Temperedness supplies a unitary central character by evaluating it at a
Haar measure on the central quotient. Restrict along the continuous scalar
map. The selector property now forces supercuspidality and triviality of
the scalar character on $\mu_n$. A real power twist of the representation
is square-integrable by `BaseChange.exists_isSquareIntegrable_realPowerTwist`.
The determinant norms agree by `BaseChange.determinantNorm_ofInstances_eq`,
so this gives essential square integrability. The unitary central character
then implies square integrability by
`IsEssentiallySquareIntegrable.isSquareIntegrable_of_unitaryCentralCharacter`.
Finally, a zero trace for any other Haar measure would imply a zero trace
for the initial one by uniqueness up to scaling and
`BaseChange.distribution_smul_measure`.
