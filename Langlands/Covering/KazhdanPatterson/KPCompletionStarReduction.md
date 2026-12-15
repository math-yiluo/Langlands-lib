# Reduction to star pullback comparisons at finite completions

`KPCompletionStarReductionStatement` says that `KPCompletionStarProductsStatement` implies `KPSquareIntegrableLiftExistenceStatement`. This is an internal reduction combining the completion and determinant twist reductions with `kpStarProductLift`.

## Comparison hypothesis

Take a finite completion of a totally complex number field containing a primitive $n$th root of unity, with $n,r>1$. Use the inverse Hilbert norm residue pairing. `KPStarProductsAtPairing` quantifies over the determinant parameter, central Steinberg kernel and compatible character, splitting data and faithful coefficient character. Start with a square-integrable irreducible linear representation with unitary scalar character trivial on $n$th roots. The hypothesis allows an equivalent smooth model of its determinant twist by an open-kernel character trivial on those roots. The model must be square integrable and satisfy `HasKPStarTraceProducts`.

The latter requires linear and covering Haar measures agreeing on injective local sheets, a finite family of genuine irreducible admissible representations with the same unitary central character, and two finite product identities. At auxiliary indices the functions on the combined list must satisfy `KPTraceRangeNorm`. The sum of products for the first list equals the product of the auxiliary target functions. For the second list, multiply each product by the corresponding covering trace. The sum must equal the same target product times the linear trace times $|n|^r$ divided by `kpCharacterLiftConstant`. This holds on all regular determinant-power supported covering tests paired with their star pullbacks, for all auxiliary arguments.

## Proof

`kpScalarPowerLiftAtPairing_of_starProducts` extends the given Steinberg data to all ranks. It transports irreducibility and the scalar action across the equivalence of the twisted representation with the chosen model. The scalar character becomes $a\mapsto\chi(a^r)\omega(a)$, which is still trivial on $n$th roots. Apply `kpStarProductLift` to the model and `kpUntwistLift` to obtain the required scalar power lift for the original representation. `kpCompletionStarReduction` uses the embedding of the number field to supply characteristic zero at its completion and applies this local implication in `kpCompletionLiftReduction`. The product identities remain hypotheses.
