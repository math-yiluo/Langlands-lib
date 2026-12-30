# Single-valuedness and transitivity through a simultaneous z-extension

`Weil.zRelativeFactor` proves [Weil.ZRelativeFactorStatement](WeilZRelative.md)
over a nonarchimedean local field of characteristic zero. Fix the simultaneous
z-extension `z` and a common absolute value. For $P_i=(h_i,g_i)$ in
$H_1(F)\times G'(F)$, write $r_{ij}$ for any value witnessed by
[IsRelativeFactorValue](WeilZExtension.md) at $(P_i,P_j)$. The two conclusions
are uniqueness for a fixed ordered pair and
$$
r_{12}r_{23}=r_{13}.
$$
These conclusions concern existing values for one extension. They do not
assert existence of witnesses or compare different extensions.

The lift rule comes from R. P. Langlands and D. Shelstad, *On the definition
of transfer factors* (1987), §4.4, p. 33
(`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).
The proof applies that rule to the relative factor of §3.7, p. 28, with a
matched reference pair.

## Evaluation at prescribed lifts

Suppose $x_i,x_j\in G'_1(F)$ are matching lifts. `ZTransferData.at_lifts`
expresses $r_{ij}$ as the inner-form relative factor at $(h_i,x_i)$ and
$(h_j,x_j)$ for the single cochain `z.inner₁.choose` realizing the lifted
twist. Indeed, $x_i$ rules out the zero clause. The remaining witness
provides two lifts and, in its relative $\Delta_{III_1}$ term, geometric
conjugators for both. [unique_lift](WeilZComparison.md) identifies these
lifts with $x_i,x_j$. Both are strongly regular by
[regular_lift](WeilZRegular.md), so [change_cochain](WeilZComparison.md)
allows the prescribed cochain.

## Proof of the two laws

When $P_1$ matches, choose its lift $x_1$. For uniqueness, take $x_2$ from
the reference side of the first witness. Apply `at_lifts` to both witnesses
at $x_1,x_2$ and use
[innerFormRelativeFactorIndependenceCharZero](WeilInnerIndependenceProof.md)
(Theorem 3.7.A). For the product, use the reference sides of $r_{12}$ and
$r_{23}$ to obtain $x_2$ and $x_3$. Evaluating all three witnesses at these
same points with the common cochain gives the hypotheses of
[innerFormRelativeFactorTransitivityCharZero](WeilInnerTransitivityProof.md)
(Lemma 4.1.A, p. 29).

When $P_1$ has no matching lift, `zero_of_no_match` leaves only the zero
clause in each witness with first pair $P_1$. Hence two such values agree,
and the product identity reduces to $0\cdot r_{23}=0$.
