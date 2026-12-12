# Proof of the reduction of the jump relation to the jump identity

`invariantIntegralJumpRelationReduction` proves `InvariantIntegralJumpRelationReductionStatement`:
`InvariantIntegralRegularityStatement` and `InvariantIntegralJumpIdentityStatement` imply
Harish-Chandra's jump relation `InvariantIntegralJumpRelationStatement` (Bouaziz 1994, §3.2,
the jump data and condition I3, printed pp. 579–580).

Let \(\mathfrak h\) be a θ-stable Cartan subalgebra and \(\alpha\) a noncompact imaginary root.

- A normalized root plane \((T, U, V)\) exists by
  `exists_normalizedNoncompactCartanRootPlane_of_isThetaStableCartan`.
- For a normalized root plane, the proof takes \(\mathfrak h' = \)`cayleyCartan`
  \(= \ker\alpha \oplus \mathbb R V\), \(V' = V\) (`right_mem_cartanZeroLieAlgebra_cayleyCartan`)
  and \(\kappa = \)`cayleyProjection`, \(\kappa(Y) = Y - \operatorname{Im}\alpha(Y) T\). The
  structural clauses are `mem_cayleyCartan`, `coe_cayleyProjection`,
  `isThetaStableCartan_cayleyCartan` and `splitRank_cayleyCartan`, all in
  `CayleyTransformCartan`.
- At a point \(x = (s, z)\) with \(\xi_\alpha(s) = 1\) and \(\xi_\beta(s) \ne 1\) for the other
  roots \(\beta \in P\) except \(-\alpha\), `mem_cartanSubgroup_cayleyCartan` puts \(s\) in
  \(H'\). `cartanRootCharacter_cayleyCartan_ne_one` shows that every point \(x'\) over \(s\)
  of the ρ-cover of a positive system \(P'\) for \(\mathfrak h'\) lies in \(\tilde H''\).
- Given the measures, the jump identity supplies the constant \(c \ne 0\). For a Schwartz
  function \(f\), clause (a) of the regularity theorem gives a smooth extension \(E\) of
  \(F_f^H\) to \(\tilde H''\). Its Schwartz bound for the word \(T :: u\) at weight \(0\)
  bounds the seminorm `rhoCoverSchwartzSeminorm` of \(E\) by a finite multiple of finite
  Schwartz seminorms of \(f\) (`schwartzDerivativeSeminorm_lt_top`). Hence
  \(\|\partial(T :: u)E\|\) is bounded on \(\tilde H''\)
  (`exists_norm_le_of_rhoCoverSchwartzSeminorm_lt_top`), and
  `exists_tendsto_rhoCoverIteratedDerivative_of_wall` of `RhoCoverOneSidedLimits` gives the
  one-sided limits \(L_1, L_2\) of \(\partial(u)F_f^H\) along \(t \mapsto x \exp^\sim(tT)\).
- The jump identity, applied to these limits, gives
  \(L_1 - L_2 = c \cdot \prod_j (\partial(\kappa(Y_j)) + i \operatorname{Im}\alpha(Y_j)
  \partial(V)) E'(x')\).
