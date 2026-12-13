# Reduction to finite places and the Weil convention

`kpCompletionLiftReduction` proves the implication `KPCompletionLiftReductionStatement`. Its hypothesis `KPCompletionScalarPowerLiftStatement` asks for lifts at finite places of totally complex number fields containing a primitive $n$-th root of unity, with $r,n>1$. It uses the inverse arithmetic Hilbert symbol. Its conclusion is `KPSquareIntegrableLiftExistenceStatement`, including the prescribed character of the entire cover center. The finite-place existence assertion is an assumption of this implication.

`KPScalarPowerLiftAtPairing` fixes the local field, rank, degree and pairing. It asks for a lift of each irreducible square-integrable linear representation whose unitary scalar character is trivial on the $n$-th roots of unity. Only the actions on the scalar power lifts are prescribed. `KPWeilScalarPowerLiftAtField` specializes this assertion to the inverse arithmetic symbol.

## Proof

The theorem `kpScalarPowerLiftAtPairing_of_inverse` compares a local field $F$ to a topologically isomorphic field $E$. Use the isomorphism of roots of unity induced by the field map when the symbol on $F$ is inverse arithmetic. For the arithmetic symbol, compose this isomorphism with inversion. By `KTheory.hilbertNormResiduePairing_ringEquiv`, in both cases the symbol on $F$ then maps to the inverse arithmetic symbol on $E$.

Transport the Steinberg kernel homomorphism by this coefficient map and the inverse change of field. Functoriality of torus defects gives the required symbol law. After rewriting the determinant twists by `steinbergKPCocycle_eq_twist_zero`, `steinbergKPCocycleRingEquiv` supplies an isomorphism of the covers respecting projection and the kernel. Transport the local splitting, the faithful coefficient character, and the linear data. The diagonal formula follows from the defect law and skew symmetry. Apply `kpScalarPowerLiftTransport` to pull the resulting lift back.

Finally `kpCompletionWithRoots` supplies a suitable field $E$ for each $F$. The result follows from `kpSquareIntegrableLiftExistence_of_higherRankScalarPowerLift`, which treats the small ranks and degrees and restores the prescribed central character.
