# Computing the omitted simple sum on a common Hecke family

`Langlands.Stabilization.Global.heckeSimpleSum` proves
[`HeckeSimpleSumStatement`](HeckeSimpleSum.md). The proof computes the
same sum in two ways. The full Hecke identity gives the error in the
shorter identity. At an elliptic parameter, simple isolation expresses
that error in terms of a single prediction.

## Subtracting the retained terms

Fix $\psi$, set $t=\Phi.t(\psi)$ and $c=\Phi.c(\psi)$, and take a
compatible family $Y$ with representatives $y_e$ and finite support $S_Y$.
Write $V_e(Y)$ for `B.contribution` at $y_e$ with the identity grouping
map. The private definition `term` is $T_e(Y)=\iota_e V_e(Y)$.
For $e\notin S_Y$, the representative $y_e$ is zero, so linearity gives
$T_e(Y)=0$ (`term_eq_zero_of_notMem_support`).

For any source $f$ matching $Y$, evaluate
[`FamilyIdentity`](HeckeFamily.md) at $c$. This gives the ambient
component $A_c(f)$ of $A=U(t)$ as $\sum_{e\in S_Y}T_e(Y)$. Subtract
the retained sum term by term. Since $D\subseteq J.\mathrm{simple}$,
every product term cancels, and we get

$$
\sum_{j\in J.\mathrm{simple}}\mathbf 1_D(j)\,T_j(Y)
 = A_c(f)-\sum_{e\in S_Y\setminus D}T_e(Y).
$$

In `remaining_iff`, the left side is a `HasSum`. First
`hasSum_sum_of_ne_finset_zero` gives the sum over the full index type
from the finite support bound. Then `hasSum_subtype_iff_of_support_subset`
restricts it to the simple subtype since the summand vanishes off $D$.
No finiteness of $D$ is needed.

If `RemainingForms` holds, use its matching source for each $Y$. The
right side is zero. Conversely, if the omitted sum is zero for every
$Y$, choose the matching source supplied by compatibility. Uniqueness
of `HasSum` makes the difference zero for that source, as required.
In particular, given the determinant hypotheses, a character mismatch
at each omitted site makes every omitted $V_j(Y)$ zero by the `stable`
field of the exclusion proved in [`heckeDeterminant`](HeckeDeterminantProof.md).

## Subtracting one simple contribution

Assume the stated simple isolation implication, lower-rank support,
separation, injectivity, ellipticity and specialization. Fix the simple
datum $i$ and take any matching source and `Late.TwistedEvaluation`
with predictions $p$. The first conclusion of
[`LateSimpleIsolationStatement`](../../Endoscopy/Classification/LateSimpleIsolation.md)
gives the sum of the actual $T_j(Y)$ over all simple $j$ as $\iota_i p_i$.

Every retained simple $j\ne i$ has zero value by hypothesis. Thus the
retained simple summand is supported on $\{i\}$, with value
$\iota_i m(Y)$ there, where $m(Y)=V_i(Y)$ if $i\notin D$ and
$m(Y)=0$ if $i\in D$. Subtracting this singleton sum (`hasSum_ite_eq`)
from the full simple sum by `HasSum.sub` gives

$$
\sum_{j\in J.\mathrm{simple}}\mathbf 1_D(j)\,T_j(Y)
 = \iota_i\bigl(p_i-m(Y)\bigr).
$$

This calculation assumes no agreement at $i$. One evaluation with
$p_i=m(Y)$ for each $Y$ forces the omitted sum to vanish. Conversely,
if the shorter identity holds, uniqueness of the sum forces the displayed
product to vanish for every matching evaluation. Since `J.coefficient`
identifies $\iota_i$ with the complex image of a positive real weight,
we can cancel it. Existence of evaluations on every family is needed
only to pass from agreement for all evaluations to a witness on each
family.
