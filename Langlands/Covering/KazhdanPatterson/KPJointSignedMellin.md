# The signed Jordan limit with a Mellin remainder

For a `SignedWordPair` $Q$, write $F$ and $U$ for its ordinary and
covering tests. Using the additive primitive $\Lambda$ of
`jordanPrimitiveMass`, define `jordanMass` by

$$
  M_Q = \sum_a \Lambda(F_a) - n\sum_{a\in K^{\times n}}\Lambda(U_a).
$$

Here $F_a$ and $U_a$ are the adèlic Jordan tests at the scalar $a$.
The first sum runs over `jordanIndices` of the ordinary classes and
the second restricts `goodJordanIndices` to global powers. This global
condition differs from the local root condition used in the cancellation
of the archimedean integral.

Suppose the signed place mass vanishes, the selected radial model and
unitary triangles are available, and the additive measure gives mass one
to a fundamental domain. With the compatible quotient and centralizer
measures, `exists_jordan_mellin` gives constants $c,e$ common to all words
and all their pairs. If $D_Q(r)$ is the ordinary Jordan period minus $n$
times its covering counterpart and $E_U(r)$ is `jordanMellinRemainder`,
then

$$
  D_Q(r) + n e E_U(r) \longrightarrow c M_Q.
$$

The proof applies `exists_jordanPeriodMellinLimits`. The ordinary
cancellation holds at every scalar by `linear_jordanCancellation`.
Anti-genuineness follows from the covering factorization, and
`cover_jordanCancellation` supplies cancellation at local powers. The
plus sign on the left results from subtracting the covering limit.

With maximal compactness and the split scalar and center matching
conditions, `exists_period_mellin` adds `tendsto_semisimpleConstant`
and applies the word scale to the sum, using `period_eq`. Thus after
removing the scaled split slope and adding the scaled $n e E_U(r)$,
the signed period tends to the product of the word scale and the sum
of `semisimpleConstant` and $c M_Q$. When $n\ne 2$
or the chosen place is not real, `exists_period_of_nonexceptional`
uses `jordanMellinRemainder_zero` to omit that extra term.
