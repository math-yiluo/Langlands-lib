# Integral normalizer representatives for parabolic cells

`normalizerDecomposition` proves `NormalizerDecompositionStatement` by
applying `normalizerDecomposition_of_oppositeFactorFixer` to
`oppositeFactorFixer`. The two positions have different roles.
The full fixer \(K_v\) at \(v\) is the right subgroup in the cell.
Integrality of the representative is measured at the special base
point \(v_0\).

Let \(S\) be the prescribed maximal split torus. The defining
cocharacter of the parabolic \(Q\) in the chart apartment factors
through \(S\). Refining its root signs gives a minimal parabolic
with rational points \(B\subseteq Q(F)\). For each relative root
element moving \(v\), `oppositeFactorFixer` puts the right factor
in a rank-one normalizer factorization in \(K_v\). The simple
reflection argument of `exists_parabolic_normalizer_of_oppositeFactor`
then gives
\[
  g=b n k,\qquad b\in B,\quad n\in N_G(S)(F),\quad k\in K_v.
\]

Apply the assumed normalizer clause at \(v_0\) to \(n^{-1}\). It
supplies an element \(d\) fixing \(v_0\) and acting on \(S(F)\) by
the same conjugation as \(n^{-1}\). Since \(F\) is infinite,
`normalizerPointsInfiniteField` identifies the centralizer of \(S(F)\)
with the rational points of the algebraic centralizer. Thus \(nd\)
belongs to \(B\). Now
\[
  g=(b(nd))\,d^{-1}k.
\]
The base point comparison `Y.base.points` gives integrality of
\(d^{-1}\), which normalizes \(S(F)\). The displayed factorization
is the required cell membership by `J.mem_cell_iff`.
