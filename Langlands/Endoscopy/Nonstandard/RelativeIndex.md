# Computing the relative index with a common subgroup

`relativeIndex_formula` proves `RelativeIndexStatement` from
[LatticeCoefficient](LatticeCoefficient.md) for every additive abelian group.
Let $A$ and $B$ be commensurable subgroups and put $I=A\cap B$.
In Mathlib, `B.relIndex A` counts the cosets of $I$ in $A$. Thus the
numerator of `relativeIndex A B` is $[A:I]$ and the denominator is $[B:I]$.
Commensurability makes both natural numbers nonzero. Their images in
$\mathbb Q$ are positive, so their quotient is positive.

Let $C$ be a common subgroup of finite index in each group. Since $C\le I$,
`AddSubgroup.relIndex_mul_relIndex` applied to the two chains gives

$$
[A:C]=[I:C]\,[A:I],\qquad [B:C]=[I:C]\,[B:I].
$$

The lemmas `inf_relIndex_left` and `inf_relIndex_right` identify the last
factor in each product with the corresponding Mathlib relative index.
To cancel the common factor, finiteness of $[A:C]$ alone suffices.
Indeed, the inclusion $I\le A$ embeds the cosets of $C$ in $I$ into those
in $A$. In Lean, `relIndex_eq_zero_of_le_right` would propagate a zero
index from $I$ to $A$, contradicting finiteness there. Hence $[I:C]$ stays
nonzero after casting to $\mathbb Q$. Cancelling it with `mul_div_mul_left`
gives

$$
\frac{[A:C]}{[B:C]}=\frac{[A:I]}{[B:I]}.
$$

Every permitted choice of $C$ therefore gives the same rational number.
