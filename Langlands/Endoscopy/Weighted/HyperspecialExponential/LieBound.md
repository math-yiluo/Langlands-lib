# Residue characteristic and nilpotence in the special fibre

`IntegralExponential.dimension_bound` specializes `WaldspurgerGroupBound` to
the split torus on the empty index type. Its inclusion as the identity
section is closed. Thus if the dimension of the Lie algebra is \(d\) and
\(e=\operatorname{ord}_F(p)\), the bound gives \(de+1<p\).
The exponent \(e\) is positive. A nonzero tangent implies \(d>0\) by
finite coordinates on the Lie algebra of a smooth group. Thus \(2<p\),
so two is nonzero in the residue field and remains nonzero in its
algebraic closure (`two_ne_zero`).

The second calculation concerns an integral matrix \(A\) whose generic
fibre is \(rB\), where \(r\) is a nonunit of the ring of integers and
\(B^m\to0\). The powers of \(r\) tend to zero by the valuation criterion
in `LocalField.valuation_lt_one_iff_tendsto_pow`. Since
\((rB)^m=r^mB^m\), the powers on the generic fibre also tend to zero.
The lemma `reduction_nilpotent` from `HyperspecialExponential.Matrix`
then gives nilpotence over the residue field. Mapping to the algebraic
closure preserves the vanishing of the same power
(`nilpotent_of_tendsto`).
