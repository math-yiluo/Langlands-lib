# Independence of ordinary residual blocks under hyperspecial transport

`Langlands.Stabilization.Geometric.hyperspecialChoice` proves
[`HyperspecialChoiceStatement`](HyperspecialIndependence.md). Its two conclusions
are invariance of the unramified functions and equality of the ordinary residual
blocks on a fixed semisimple part \(p\). The two bases on \(p\) may differ.
Only their stable elements have to correspond as linear forms on the common
space of tests.

## Transport of the unramified functions

`unramifiedTransport` proves `UnramifiedTransportStatement`. Fix a pair
\(q=(G,M)\) and a class \(\ell\). The equivalence \(\tau_q\) goes from the
bounded classes of the second expansion \(E'\) to those of the first \(E\).
The two transport hypotheses give
\[
  \Delta'(\ell,k) r'(k) = \Delta(\ell,\tau_q k) r(\tau_q k).
\]
Apply `finsum_congr` to (8.1) for \(E'\), then `finsum_comp_equiv` to
reindex along \(\tau_q\). The result is the right side of (8.1) for \(E\).
This reindexing works for Lean's `∑ᶠ` without a separate finiteness assumption
on the bounded classes or a deduction of finite support from (8.1).

Function extensionality gives `t = X.transferred`. After substitution,
`X.withTransferred X.transferred` is definitionally equal to `X` because
`withTransferred` changes only that field. Thus `stableFunction` agrees on
both systems by reflexivity, including all recursive terms defining \(s^G_M\).

## Recovering a residual block from stable coordinates

Write \(R_C\) for `C.invariantBlocks .orbital p - C.properSum .orbital p`.
The definitions of `invariantBlocks`, `residualCoordinates` and
`CoefficientFibre.stableCoeff` give
\[
  b_C := \texttt{C.residualCoordinates .orbital p} = (D.B\ p).\mathrm{repr}(R_C).
\]
Let \(I_D\) be the subtype of \(d\) in `D.delta p` for which
`⟨p, d⟩ ∈ D.Δ`. Two lemmas in `HyperspecialIndependence` give the identity
\[
  R_C.\mathrm{val} = \sum_{d\in I_D} b_C(d)\,(D.B\ p\ d).\mathrm{val}.
\]

1. `val_eq_finsum` expands any vector in a subspace of linear forms using
   `Basis.linearCombination_repr`. `Submodule.coe_sum` passes to the ambient
   space. Each term vanishes when its coordinate is zero, so the finite support
   of the coordinate vector contains the support of the summands.
   `finsum_eq_sum_of_support_subset` therefore gives the sum over the whole basis.
2. `residual_val_eq` applies this expansion to \(R_C\). It rewrites the sum over
   \(I_D\) as a conditional sum over the whole basis using
   `finsum_subtype_eq_finsum_cond` and `finsum_eq_if`. The given vanishing in
   Global Theorem 1′(b) makes the discarded terms zero.

## Comparison on the semisimple part

`hyperspecialIndependence` proves `HyperspecialIndependenceStatement`.
For a stable index \(d\) and its image \(e(d)\), the two assumed expansions
combine (10.11) with the full Levi contribution from (8.7). They already
express both coordinates in the same form
\[
  \sum_{M\in\mathrm{levi}} w_M
  \sum_{\ell\in\mathrm{cls}(d,M)} b_S(d,M,\ell)\,s^G_M(\ell).
\]
The expansion hypotheses supply the common data and the expression of the
full Levi term in this form. By `unramifiedTransport` the two choices of
\(s^G_M\) agree. Hence \(b_{C_2}(e(d))=b_{C_1}(d)\).

Apply `residual_val_eq` on each side and reindex the second sum along \(e\).
The hypothesis on \(e\) identifies the basis forms, and the coordinate
equality identifies their scalar multipliers. This proves equality of the
residual blocks in the ambient space of linear forms. `hyperspecialChoice`
pairs this result with `unramifiedTransport`.

## Sources and scope

Mœglin and Waldspurger define \(SA^G(V,\mathcal O)\) by subtracting the proper
transfers and state dependence only on adjoint conjugacy classes in VI.5.2(1).
VI.5.5 relates the untwisted case to Arthur's proof. The comparison here takes
the class transport, the two expansion formulas and vanishing off the stable
basis as hypotheses. Constructing the transport from conjugating elements and
deriving the coefficient formulas are separate steps.

- J. Arthur, *A stable trace formula I. General expansions* (2002), §7, Global
  Theorem 1′(b), p. 95, §8, (8.1) and the following remark, p. 105, (8.7),
  p. 109, and §10, Proposition 10.3(b), (10.11), p. 137.
  `arthur-stable-trace-formula-I`, SHA-256
  `16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`.
- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 2 (2016), VI.5.2, p. 694, and VI.5.5, p. 697.
  `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
