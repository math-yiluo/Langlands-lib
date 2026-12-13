# Reduction to scalar power actions in higher rank

`KPHigherRankScalarPowerLiftStatement` asks for a lift when both the rank and the cover
degree exceed one. It retains the field, Hilbert pairing, Steinberg construction, local
splitting data and faithful coefficient character of `KPSquareIntegrableLiftExistenceStatement`.
The linear representation is irreducible and square-integrable with unitary central
character $\omega$ trivial on $\mu_n(F)$. The desired genuine smooth representation
is essentially square-integrable modulo the centre for every Haar measure on the
quotient. It satisfies `IsKPCharacterLift` (which includes irreducibility), and the
section at the scalar $a^n$ acts by $\omega(a)$.

`kpSquareIntegrableLiftExistence_of_higherRankScalarPowerLift` proves that this
existence assertion implies `KPSquareIntegrableLiftExistenceStatement`. This is a
reduction internal to the two formulations. The proof uses `kpRankOneLiftExistence`
and `kpDegreeOneLiftExistence` for the two boundary cases. In higher rank and degree,
compatibility with the prescribed cover character forces $\omega$ to be trivial on
$\mu_n(F)$, and `squareIntegrable_of_unitary_scalarCharacter` removes the essential
twist from the linear hypothesis. The diagonal formula for `steinbergKPCocycle` and
the determinant twist give the torus pairing for the full cover. For either choice
of Hilbert pairing, skew symmetry and the description of its radical then allow
`kpChangeLiftCentralCharacter` to impose the prescribed character on the entire
centre. The higher-rank existence assertion itself is a hypothesis of this implication.
