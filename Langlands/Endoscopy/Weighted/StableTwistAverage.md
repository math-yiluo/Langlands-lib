# Stable trace as a coefficient of the finite twist counts

For a finite abelian group $S$ and $f:S\to\mathbf C$, `TwistAverage.coefficient` is
$$
 T(\psi)=\frac{1}{|S|}\sum_{l\in S}\psi(-l)f(l).
$$
Orthogonality on the dual group gives $\sum_\psi\psi(l)T(\psi)=f(l)$ by interchanging sums. In particular $T(1)$ is the mean of $f$. It is also the mean of $f\circ\pi$ for any surjection of finite groups $\pi:B\to S$. For this last assertion, sum $f(l+\pi(b))$ over $(l,b)$. Translation in $S$ preserves the sum over $l$. Lifting $l$ to $B$ and translating in $B$ preserves the sum over $b$. Equating the results proves `quotient`.

Let a commutative group scheme $G$ act on a separated scheme $X$ over a finite field $k$, both locally of finite type and quasi-compact over $k$. Choose a section $s$ of the geometric component projection and a surjection $\pi$ of the component group onto $S$. `FixedCounts` requires that the number of geometric points fixed by the twist of geometric Frobenius by $s(g)$ equal $f(\pi(g))$ for each component $g$.

Under the prime and coefficient hypotheses of `StableTrace`, `TwistAverage.stable` identifies $T(1)$ with the image in $\mathbf C$ of the stable compactly supported Frobenius trace. Indeed `schemeAverage` applied to the trivial character expresses the mean over the components as the cardinality of the twisted groupoid times the rational order of the neutral group. `stableTrace_eq` gives the same expression for the trace. Passing to the quotient average proves the assertion. No interpretation of the other Fourier coefficients as cohomological traces is needed here.

Finally `TwistAverage.points` takes $f(l)$ to be the groupoid cardinality at twist $l$. Under the product decomposition and residual cardinality hypotheses of `LabelledPointFibres` and the fixed-point hypothesis above, `evaluate` supplies the character sums for `UnitCoeffLabels.twistedPoints`. The resulting point data on the based chamber cells have the prescribed stable trace at the trivial character. The action, decomposition and identifications of the individual fixed-point counts remain hypotheses.
