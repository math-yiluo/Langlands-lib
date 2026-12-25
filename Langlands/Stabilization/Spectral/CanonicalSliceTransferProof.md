# Transfer of separation to the canonical level selection

`Langlands.Stabilization.Spectral.canonicalSliceTransfer` proves `CanonicalSliceTransferStatement` of the module `Langlands.Stabilization.Spectral.CanonicalSliceTransfer`. Write \(\rho\) for the canonical right action on \(L^2\), so that `B.action` is the character twist \(g\mapsto \xi(g)\,\rho(g)\) with \(\xi = B.\xi\), and write \(r\) for `canonicalLabel B.ξ B.continuous_ξ s`.

## The trivial character

If \(\xi = 1\), unfolding `canonicalLabel` selects the first branch of its `if`, so \(r = s\). This is the first conjunct of the statement.

## Separation

`DiscreteTermSeparation I R X U S` says that for every \(t\) the compression of \(X_t\circ U\) to the closed span of the parts \(S\) is trace class and \(I_t\) equals its trace plus \(R_t\). The proof shows that the closed span and the operator are both unchanged in passing from the normalized action to the canonical action. The private lemma `change_span` then carries the trace-class assertion and the trace identity across these two equalities, for each \(t\).

**The closed spans.** The closed span of `s.parts L V B.action B.norm_action` equals the closed span of `levelSelectedParts hG hsmooth r.ν L V r.c`.

- If \(\xi = 1\), then \(r = s\). Moreover `B.action` equals \(\rho\), because the twist by the trivial character is the identity (`characterTwist_apply`). The private lemma `span_eq_of_rep_eq` identifies the two spans once the representations agree.
- Otherwise, the outside subgroup \(K\) = `CanonicalSelectedTrace.outside L V` is compact by hypothesis. `compactSubgroup_le_normOneSubgroup` places it in the norm-one subgroup, where \(\xi\) is trivial by `B.normOne`. The restriction of \(\xi\) to the infinite adelic points is smooth: apply `LinearLieGroup.finiteDimensionalUnitHomSmooth` to the continuous homomorphism into \(\mathbb C^\times\). Let \(\ell\) be `twistDifferential` of \(\xi\) at infinity; it vanishes on brackets by `twistDifferential_lie`. Unfolding `canonicalLabel` in this branch gives
  \[
     r = \bigl(s.\nu\circ\operatorname{centerShift}(-\ell),\ g\mapsto \xi(g)^{-1}s.c(g)\bigr).
  \]
  `selectedSubspace_characterTwist_of_contMDiff` applies to \(\rho\), \(\xi\), the label \(r\) and \(K\). It says that the selected subspace of the twisted action at \(\bigl(r.\nu\circ\operatorname{centerShift}(\ell),\ \xi\cdot r.c\bigr)\) equals the selected subspace of \(\rho\) at \((r.\nu, r.c)\). By `centerShift_neg`, \(r.\nu\circ\operatorname{centerShift}(\ell) = s.\nu\). Also \(\xi(g)\,\xi(g)^{-1}s.c(g) = s.c(g)\) because \(\xi(g)\neq 0\). After these rewrites the two sides are the two closed spans. Indeed `selectedSubspace`, `selectedSpan` of `Label.parts` and `selectedSpan` of `levelSelectedParts` are each the closure of the supremum of the same selected parts.

**The operators.** For each vector \(x\), `integratedOperator_apply` writes both integrated operators as Bochner integrals. The normalized action on \(f_t\) has integrand \(f_t(g)\,\xi(g)\,\rho(g)x\). The canonical action on `shift B.ξ 1 f_t` has integrand \(\bigl(1\cdot\xi(g)\,f_t(g)\bigr)\,\rho(g)x\). These agree by associativity of scalar multiplication and commutativity of multiplication in \(\mathbb C\). The same operator `B.U` is composed on the right in both cases.
