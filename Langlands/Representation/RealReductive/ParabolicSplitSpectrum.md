# Downward translation and normalized induction

Fix a Cartan splitting $e$ and a weight transport $f$ from a compact Cartan
of the group to this Cartan sum. The zero Levi Cartan is also compact.
`IsSplitCartanShift` requires that the transported upper parameter
$f(\lambda+\mu)$ have split and Levi parts $(\nu,s)$ and that the transported
bottom weight $f(-\mu)$ have parts $(\xi,\eta)$. By linearity the target
$f(\lambda)$ has parts $(\nu+\xi,s+\eta)$.

`IsCartanLeviSplitting.translation_normalizedInduction` treats a connected
group with inner type assumed for the group and zero Levi. The target
$\lambda$ is imaginary and dominant. The finite-dimensional irreducible factor
$F$ has bottom weight $-\mu$ for the given positive system. Suppose the two
admissible inducing modules have infinitesimal characters represented by $s$
and $s+\eta$, and that translating the first to the latter character by the
split weight space $F_\xi$ gives the second. Then translating the induction
at $\nu$ by $F$ to the character represented by $\lambda$ gives the second
induction at $\nu+\xi$, up to Harish-Chandra module equivalence.

The proof derives the uniqueness condition of `ParabolicSplitTranslation`.

* `exists_weight_of_tensorBlock` uses the shifted highest-weight character
  bound of `HighestWeightTensorIdentity` with a basis of Cartan weight vectors,
  as in the bottom-weight argument in `CompactCartanBottomFactor`. Thus a
  nonzero generalized block on a split layer $F_\zeta$ has parameter $s+\gamma$
  for some occurring zero Levi weight $\gamma$ of that layer.
* `ParabolicSplitCartan` supplies the spanning hypothesis and a weight
  $\omega$ of $F$ transporting to $(\zeta,\gamma)$. The center projection
  formula in `InducingCartanCharacter` identifies the induced character with
  that of $\lambda+\mu+\omega$.
* Write $\omega=-\mu+\sum\alpha_i$ with $\alpha_i$ positive. Equality with
  the target character implies equality of the trace Casimir scalars. By
  `eq_nil_of_traceCasimir_eq_of_add_sum_positive` the list of roots is empty.
  Restricting the resulting bottom weight to the two summands gives
  $\zeta=\xi$ and $\gamma=\eta$.

The bottom vector ensures that $F_\xi$ occurs. The uniqueness just proved
and the assumed zero Levi equivalence give the full induction comparison.
