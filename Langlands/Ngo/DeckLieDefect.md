# Descent from split normalization sections to local Lie defects

The invariant dimension of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Corollary 4.9.4, printed p. 70, involves both a Weyl group and a
splitting cover. The linear algebra of the local sum used in §5.7.2,
printed pp. 103–104, is the following specialization of
`Langlands.Representation.deckInvariantsEquiv`.

`deckLieDefectEquiv` takes a scheme over $K$, a map $\xi$ into it and
compatible actions of the semidirect product of the Weyl group with a
finite group $\Theta$ acting on the root datum. Suppose there is a
$K$-linear equivalence from `NormalizationDefectSections y ξ` to
$$\prod_{i\in I}\prod_{\theta\in\Theta}
  \operatorname{Local.normalizationQuotient}(a_i)$$
for finitely many toral arcs with finite cameral algebras. The equivalence
must take inverse geometric pullback by $(w,t)$ in coordinate $(i,\theta)$
to the local quotient action of $\varphi(\theta)w$ on the coordinate
$(i,\theta t)$, where $\varphi$ is `weylAction act`. Constructing this
equivariant decomposition is a geometric hypothesis of the equivalence.

`dualDeckAction_inl` identifies the restriction of the dual lattice action
with the toral Lie representation using `deckCharacterAction_inl`. Hence
the fixed tensors defining `normalizationDefectInvariants` are linearly
equivalent over $K$ to the product of the `Local.lieDefect` spaces. The
general descent equivalence uses $R=K[[t]]$ as the ring acting on the
local quotients. For a specified finite enumeration and finite-dimensional
local defects, `deckLieDefect_sum` takes dimensions using the finite
product formula. It computes `equivariantNormalizationDefect` as the sum
of `Local.lieDefectDimension` over $I$.
