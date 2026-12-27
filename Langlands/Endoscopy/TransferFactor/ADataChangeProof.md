# The $a$-data calculation for the hypotheses of `RelativeSteps`

`deltaZeroADataChange_of_isQuasiSplitTransferData` proves
`Langlands.Endoscopy.TransferFactor.DeltaZeroADataChangeStatement`.
This specialization is vacuous. The correspondence in the unqualified
`IsQuasiSplitTransferData` imposes incompatible conditions on group schemes
outside the class of tori, as explained under
[Scope in WeilRelativeStatements](WeilRelativeStatements.md#scope).
For the formulation with a correspondence on tori and a dense Weil action,
see `Weil.DeltaZeroADataChangeStatement` in [WeilRelativeSteps](WeilRelativeSteps.md).

The calculation itself uses only the reductivity of $G$ from the fixed data.
It follows Langlands and Shelstad, *On the definition of transfer factors*,
Math. Ann. **278** (1987), Theorem 3.7.A and the remark that follows it
(PDF pp. 28–29). Suppose the choices for a fixed pair are admissible before
and after replacing $a$ by $a'$. Write $b_\alpha=a'_\alpha/a_\alpha$ and let
$X$ be the product of $\chi_\alpha(b_\alpha)$ over representatives of the
symmetric Galois orbits of roots outside $H$.

1. By [`deltaIValueADataChange`](ADataChangeValueProof.md), a value $v$
   of $\Delta_I$ gives the value $vX$ for the new choice (Lemma 3.2.C).
   The orbit computation for Lemma 3.2.D uses the norm criterion and
   coinvariants of a signed lattice in place of Shapiro's lemma.
   [`deltaIADataChangeFromValue`](ADataChangeValueReduction.md) applies
   this result to the value selected by `deltaI`. The proof identifies
   the new selected value with $vX$ by applying
   [`IsDeltaIValue.unique_of_rootDatum`](WeilDeltaIComparison.md) to
   the two witnesses, using reductivity and the admissible root datum.
2. [`deltaZeroADataChangeReduction`](ADataChangeReduction.md) applies
   `deltaII_aDataChange` (Lemma 3.3.C). Each root argument is multiplied
   by $b_\alpha^{-1}$. Opposite asymmetric orbits cancel by equivariance,
   $b_{-\alpha}=b_\alpha$ and $\chi_{-\alpha}=\chi_\alpha^{-1}$, leaving
   the multiplier $X^{-1}$ for $\Delta_{II}$.
3. Unfolding `deltaZero` leaves $\Delta_{III_1}$ unchanged because the
   torus, points and $s_T$ are fixed. The inputs of $\Delta_{III_2}$,
   including the Weil characters and root data, are fixed as well.
   $\Delta_{IV}$ depends on the same inclusions, embedding, point and
   absolute value on both sides. These three equalities hold by definition.

The two multipliers cancel by `Units.mul_inv`, proving equality of the
products without using the correspondence conditions.
