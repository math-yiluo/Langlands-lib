# A common covering central character in trace comparisons

`kpTraceCommonCenter` proves `KPTraceCommonCenterStatement` under the torus, skew symmetry and radical assumptions of `KPChangeLiftCentralCharacterStatement`. Given a genuine irreducible admissible covering representation and a genuine central character agreeing with its scalar-power action, there is a genuine irreducible admissible representation on the same vector space having the prescribed central character. Its distribution agrees with the original on every Schwartz–Bruhat function supported above determinants that are powers of the given degree, for every Haar measure. Unitarizability and square-integrability modulo the center each pass to the new representation when present.

## Derivation

Schur's lemma gives the original central character. Its quotient into the desired character is trivial on central elements with power determinant because each such element factors into a coefficient and a scalar power. Apply `exists_smoothCharacter_extend_center_of_powerLevi` with one block, as in the change of central character for a lift. This gives a smooth twist trivial on the entire determinant-power preimage. Its values are roots of unity because raising any element to the degree lands in that preimage. Thus the unitary twist theorems apply.

For the trace assertion, `kpTrace_twist_on_support` applies `Character.distribution_twist_weightedTest`. Multiplication by the twisting character fixes each function supported on its kernel. The argument works before a character lift has been established.
