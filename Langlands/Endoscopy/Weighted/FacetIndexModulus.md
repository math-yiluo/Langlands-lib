# Relative indices under conjugation and linear contraction

The two lemmas here express the group and linear sides of
`CocharacterIndexBoundStatement` in measure-theoretic terms.

`inv_modulus_le_relIndex` restricts a compact open subgroup \(J\) to
a closed subgroup \(Q\) containing \(g\). For \(H=J\cap Q\), the
intersection \(H\cap gHg^{-1}\) has measure at most that of \(gHg^{-1}\).
By `Haar.relIndex_mul_measure` and the conjugation rule
`Global.LocalModularCharacter.measure_conj_image`, the index in \(H\)
is therefore at least \(\Delta_Q(g)^{-1}\). Pullback along the subgroup
inclusion and monotonicity bound this index by the index in \(J\).

`relIndex_eq_det` concerns a finite-dimensional space over a
nonarchimedean local field. If \(T^{-1}J=K\subset J\) with \(J\) compact
open and \(K\) open, then the index of \(K\) in \(J\) equals the absolute
value of the determinant of \(T\). The proof compares the same relative
index formula for additive Haar measure with `map_linearEquiv_addHaar`,
using `haarAbsoluteValueComparison` to express the determinant in the
residue-field normalization.
