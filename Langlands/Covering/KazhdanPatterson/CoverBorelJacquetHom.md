# Intertwiners from the Jacquet module of a covering principal series

Take a `BorelCoverDatum` with the hypotheses of `jacquetGradedIso` and a list
of ordered double cosets whose representatives \(x_i\) lift permutation
matrices. On each quotient of `jacquetObjectFiltration`, the geometric lemma
identifies the \(M\)-action with the action on \(\tau_1\) precomposed with
\(l\mapsto x_i^{-1} l x_i\). `jacquetObjectFiltration_graded_apply` transfers
the resulting scalar action of the centre to that quotient. The module
also proves that this conjugation is surjective by using conjugation by
\(x_i\) as its inverse.

Assume the scalar characters \(\chi_i\) on the successive quotients are
pairwise distinct and the centre acts on \(\tau_2\) by \(\omega\).
`rank_jacquet_hom_eq_zero` gives rank zero for the maps from
\(r_P^E(i_P^E\tau_1)\) to \(\tau_2\) if every \(\chi_i\) differs from \(\omega\).
`rank_jacquet_hom_eq_graded` gives the rank of the maps from
\(\tau_1\circ\operatorname{Ad}(x_i^{-1})\) to \(\tau_2\) when \(\chi_i=\omega\).
The proof applies the intertwiner formulas of `CentralCharacterHom` to the
object filtration of Bernstein and Zelevinsky's geometric lemma and
transports the rank using `jacquetGradedIso`.
