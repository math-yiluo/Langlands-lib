# Tensor character expansion on a compact Cartan slice

Fix a regular point \(b\) of a compact Cartan subgroup. Its translated slice
\(y \mapsto b\exp y\) stays in the regular set near zero. The opposite-root
factors in Harish-Chandra's character formula are the factors
\(1-a_i\exp(\alpha_i(y))\), where \(a_i\) is the adjoint eigenvalue at \(b\)
and \(\alpha_i\) is the negative root of the corresponding basis vector.
Regularity makes each factor nonzero on this neighborhood.

`FiniteDimensionalCartanTraceData.character_mul_trace_cartanExpansion` divides
by that product and multiplies the discrete-series Weyl sum by the trace. In
each Weyl summand the trace can be evaluated in the conjugated weight basis,
since trace is invariant under conjugation. A weight \(\omega_i\) then adds its
Weyl translate to the exponent of the discrete-series term. The resulting
geometric exponential has exponent \(w(\lambda+\mu+\omega_i)-\rho_\Delta\),
and its numerator coefficient is
`FiniteDimensionalCartanTraceData.tensorCartanCoefficient`. This is the
product of the discrete-series sign, the Weyl coefficient, the numerator
character at \(b\), and the trace coefficient at \(n_w^{-1}bn_w\), where
\(n_w\) represents \(w\).

This is the compact Cartan expansion used in the tensoring argument of Knapp,
*Representation Theory of Semisimple Groups* (1986), Proposition 10.44 (b),
printed pp. 379–381, and the proof of Theorem 12.26 (a), printed pp. 460–466.
The Lean proof uses the character formula and the Cartan weight trace
expansion as inputs.
