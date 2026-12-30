# Induction for the passage to orbital coefficients

`ordinaryLevelInduction` proves `OrdinaryLevelInductionStatement`. It implements
the use of the smaller stable formulas on p. 139 in the argument for Proposition
10.3 and Corollary 10.4 of Arthur, *A stable trace formula I. General expansions*,
§10, pp. 137–141. All coefficient families belong to one solution of the
recursion.

## Inductive hypothesis

The induction measure is `inductionRank`. The decrease for each proper auxiliary
datum follows from `ordinaryLevels`. Closure of $P$ puts the corresponding
setting $n$ back in $P$, so the induction hypothesis gives `Result` at $n$.
The equality `J.sM = R.sM n` identifies the stable functions in (10.11)
with the prescribed ones. Since the auxiliary group is quasi-split, we
can use this formula. Applying the implication in `Result` to the supplied
`Products` and `GlobalOne` at $n$ also gives Global Theorem 1′ there. We use the
latter for vanishing of its orbital residual coefficients outside the stable
subset. This is the step that permits replacing the lower sum on the original
places by the entire residual form.

## The two differences

Fix a test $f$ and the transfers $g_e$ supplied on $V$ by `LocalInputs`.
For a sufficiently large $S$ the enlarged setting is a member of the solution.
Transporting support and matching along this identification gives the transfer
and evaluation hypotheses at $S$, using the given product domains.

For the invariant difference, `levelEvaluation` applies the expansion (2.8)
at $f$. With $u$ the unit on the added places and $t$ a compatible family of
constant terms, it gives
$$
 I_{\mathrm{orb}}(f)-I_{\mathrm{ell}}(f\otimes u)
 = \operatorname{invariantProper}(W,t).
$$
The right side is the sum of the invariant rows on the proper Levis,
evaluated at $t$ and weighted by their Weyl ratios.

For each $e$, `LevelTransfers.gap` subtracts the regrouped auxiliary
form at $g_e$ from the original lower orbital form at $g_e$. Apply
`auxiliaryLevel` to $g_e$, with the smaller formula and vanishing just
obtained. The identification `Fits` and the elliptic conditions at the enlarged
level allow this result to apply to the indicated transfer of the product
test. This identifies the difference with the smaller stable orbital form
minus the stable elliptic form at the enlarged level and evaluates it as
`stableProper`. Let $B_e(k)$ be the `stableSummand` on the smaller Levi
indexed by $k$, with the chosen constant terms and prescribed stable functions.
Reindex by the equivalence $\pi_e$ supplied by `prime` using `finsum_comp_equiv`.
The equality `primeRatio` then gives the coefficients used by the pair classes,
$$
 H.\mathrm{gap}(e)
 = \sum_k W_n.\mathrm{ratio}(k)\,B_e(k)
 = \sum_j \mathrm{primeRatio}(e,j)\,B_e(\pi_e(j)).
$$
The threshold works for every choice of comparison rows and compatible
transfers at that level with the fixed $g_e$.

## A common level and the conclusion

There are finitely many $e$, so intersect these eventual conditions with those
for the comparison rows, support and the invariant evaluation at $f$.
Each added place must lie outside both exceptional sets or belong to
`extra`. In this range `levelUnitTransfer` applies the
group case of (8.2) to complete the transfers. This keeps the original $g_e$
fixed. The invariant evaluation and the reindexed auxiliary differences now
supply the two equalities in `GapData`. The remaining entries come from the
local and Levi correspondence data. The resulting `UnramifiedData` has exactly
the prescribed functions. Applying `ordinaryPassage` gives (10.10) and
(10.11) with a common threshold for the indicated indices of each part.
Outside the stable domain in the quasi-split case, the assertion here is
$b-\mathrm{fullStableRow}=0$. Vanishing of $b$ itself at the smaller
settings came from their orbital comparison.

At the current setting the further conclusion is conditional. Given
`Products` and `GlobalOne` there, `ordinaryPassage` gives `GlobalOnePrime`,
including orbital comparison, the identities of forms, stability of the
residual form in the quasi-split case and comparison on each part.
