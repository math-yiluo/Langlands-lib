# Indices of maximal-ideal trace duals

Let \(K\) be a nonarchimedean local field, \(V\) a finite-dimensional \(K\)-vector space and
\(A = \mathrm{End}_K(V)\). For an \(\mathfrak o_K\)-submodule \(P\) of \(A\), `traceLatticeDual P` is
the set of \(x\) with \(\operatorname{tr}(xy) \in \mathfrak p_K\) for all \(y \in P\) (the dual
\(P^*\) of Bushnell–Kutzko (1.1.4)). This module proves that duality reverses relative indices,
which is Bushnell–Kutzko (5.1.5), printed p. 159.

Finiteness comes first. `finiteIndex_of_ideal_smul_le` and `finiteIndex_of_smul_le` show that
\(P'/P\) is finite when \(P'\) is finitely generated and \(\mathfrak p_K P' \subseteq P\);
`relIndex_ne_zero_of_pow_smul_le` gives the same when a power \(\mathfrak p_K^N P' \subseteq P\).

For one step, \(P \subseteq P'\) with \(\mathfrak p_K P' \subseteq P\), the trace of \(xy\) with
\(x \in P^*\) and \(y \in P'\) is integral (`trace_mul_mem_integer_of_smul_le`).
`residuePairing` composes its residue with a nontrivial additive character of the residue
field. This gives a pairing of \(P^*\) with \(P'\), trivial on \(P'^*\) in the first variable and
on \(P\) in the second. Its left kernel is exactly \(P'^*\). The right kernel is exactly \(P\),
using the double-duality theorem `traceLatticeDual_dual_of_fg`. The published inequality
`index_le_of_quotientCharacterPairing`, applied in both directions, gives
`relIndex_traceLatticeDual_of_smul_le`: \([P^* : P'^*] = [P' : P]\).

`relIndex_traceLatticeDual_of_uniformizerPower_le` extends this to \(\mathfrak p_K^N P' \subseteq P\) by induction on
\(N\), through the intermediate lattice \(P + \mathfrak p_K P'\). It also records that the index is
finite. Finally `indexRatio_traceLatticeDual` proves
\((P_1 : P_2) = (P_2^* : P_1^*)\) for finitely generated \(P_1, P_2\) with finitely generated
duals, when a common power of \(\mathfrak p_K\) moves both into \(P_1 \cap P_2\). The proof computes
both ratios over \(P_1 \cap P_2\), whose dual is \(P_1^* + P_2^*\) by `traceLatticeDual_inf_of_fg`.
