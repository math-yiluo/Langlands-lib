# Valuations of transverse sections

`DiagonalModel.Transverse.valuation_le_one` bounds the order of the reduced discriminant of a transverse tuple at an evaluation of the first rational chart. The chart map must be integral for the additive valuation, the parameter must have value zero, and some element of the chart ring must have value one. The test universe for transversality here is the universe of the original finite fields. The target valued field can be in any universe.

The algebraic step works for a nonnegative additive valuation $v$ with values in $\mathbb R\cup\{\infty\}$ on a Dedekind domain $A$. Its centre $Q=\{a:v(a)>0\}$ is prime. If $v(y)=1$, then $Q$ is nonzero and hence maximal. Suppose $a\notin Q^2$. If $v(a)>0$, write $(a)=QJ$ by ideal divisibility. Then $J$ is not contained in $Q$, so choose $b\in J\setminus Q$. We have $yb=ad$ for some $d\in A$. Thus
$$1=v(y)+v(b)=v(a)+v(d)\ge v(a).$$
This also gives the desired bound in conjunction with the immediate case $v(a)=0$.

Pull the valuation back along the chart map. Since the centre avoids the parameter, `SimpleAway` excludes the square of this centre. Apply the algebraic step to the evaluation of the reduced discriminant on the section components, using `SimpleSections.simpleAway` and functoriality of polynomial evaluation.
