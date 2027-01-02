# Computing the two smooth-dual mates

`Connected.rationalSmoothExchange` proves
[`RationalSmoothExchangeStatement`](SmoothExchange.md) for the two second
adjunctions defined in [`FiniteAdjunction`](FiniteAdjunction.md). Both
specified mates recover `Finite.jacquetDual`. The proof uses the unit
criterion `AdjunctionLift.mate_iff_unit` to identify the maps, then the
component formulas in `InductionMates` to obtain the exchange identities.

## The two unit calculations

Write $D,E$ for the inverse functors of the dualities $d,e$ on the ambient
and Levi categories. Use function order for composition. In each calculation
$I$ denotes the induction functor in that orientation, while $S$ and $R$
always denote standard and opposite Jacquet restriction. The comparisons are
$\alpha:D I^{\mathrm{op}}\simeq I E$ and
$\beta:S D\simeq E R^{\mathrm{op}}$. Write $\eta^p$ for the unit of $p$.

For standard induction let $p:S\dashv I$ and let $q:I\dashv R$ be
`dualAdjunction`. In `standard_dual_mate` the inverse mate correspondence
reduces the equality of forward maps to the unit equation
$$
  \alpha^{-1}_{R^{\mathrm{op}} X}\, I(\beta_X)\,\eta^p_{D X}
  = D(\eta^{q^{\mathrm{op}}}_X).
$$
Indeed $q^{\mathrm{op}}$ is the restriction of $p$ along $D,E$ using
$\beta,\alpha^{-1}$. The equation is exactly Mathlib's
`Adjunction.map_restrictFullyFaithful_unit_app` for that restriction.

For opposite induction take $p:R\dashv I$ and let $q:I\dashv S$ be
`oppositeDualAdjunction`. In `opposite_dual_mate` comparison of the inverse
maps gives the unit equation
$$
  \beta_{I^{\mathrm{op}} Y}\, S(\alpha^{-1}_Y)\,\eta^q_{E Y}
  = E(\eta^{p^{\mathrm{op}}}_Y).
$$
Here $q$ restricts $p^{\mathrm{op}}$ along the forward functors of $e,d$.
Apply the faithful forward functor of $e$ and postcompose with its counit
at $R^{\mathrm{op}} I^{\mathrm{op}} Y$. This permits the same restricted
unit formula, now with the two reversed comparisons.

The lemma `reverse_counit` evaluates a reversed comparison at an inverse
image. Composing with the forward image of the original comparison and the
target counit gives the image of the source counit, by the triangle identity
and naturality. After using naturality of the reversed Jacquet comparison,
apply this lemma first to $\beta$ and then to $\alpha^{-1}$. The remaining
equality is naturality of $\eta^{p^{\mathrm{op}}}$ at the counit of $e$.

## Component equations

Specialize $\beta$ to `Finite.jacquetDual` and $\alpha$ to the integral
induction comparison for each parabolic. In `exchanges_of_mates`,
`mates_unit` and `mates_counit` give the first pair of component equations,
and `mates_symm_unit` and `mates_symm_counit` give the second. Substitute
`Finite.jacquetDual` for `secondToFirst` in the standard case and for
`firstToSecond` in the opposite case. The two remaining mates keep their
respective definitions.
