# Transferring the canonical linear trace to the matrix quotient

`kpTraceLinearUnitary` pulls back canonical $L^2$ classes to the determinant norm one matrix quotient. The quotient carries the measure transported in `KPTraceLinearMeasure`. The homeomorphism preserves measure in both directions, so pullback is an isometry and inverse pullback proves surjectivity. The identity `kpTraceLinearQuotientHomeomorph.translate` and composition of pullbacks prove that this unitary intertwines `kpTraceLinearAction` with `quotientRightRegular`.

The group measure here is the pushforward of the norm one group scheme Haar measure by `normOneAdelicHomeomorph`. The lemma `kpTraceLinearUnitary.haar` verifies its Haar and right invariance properties using `normOneHaarRightInvariant`.

Suppose a trace class operator on the canonical space is given by integration against a scalar function on the determinant norm one matrices for this group measure. `kpTraceLinearUnitary.trace` proves `kpTraceOperatorTrace` with the same trace. Conjugation by the unitary preserves trace class and trace by `isTraceClass_and_operatorTrace_eq_of_intertwines`. Commuting the isometry with the integral and applying the translation identity gives the required integral on the compatible quotient of `kpTraceLinearQuotientHomeomorph.compatible`.
