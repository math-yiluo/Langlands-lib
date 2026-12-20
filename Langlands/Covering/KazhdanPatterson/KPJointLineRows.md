# Mixed word multipliers and spectral row integrals

Equip $I\times\mathbb R$ with counting measure times Lebesgue measure,
where $I$ is countable with measurable singletons. For a family $v_i(t)$
satisfying `UnitaryLine` at every outside place, `unitaryWordMultiplier`
acts on the complex $L^2$ space by multiplication by
$w_l(i,t)=\operatorname{word}(l,v_i(t))$. The bound and continuity in
`unitaryLine_word_bound` give a measurable $L^\infty$ weight. The operator
uses the Hölder map for complex multiplication. Its almost everywhere
formula gives the identity for the empty word and the composition law for
concatenation.

The main application `PeriodCells.integral_diagonal_line` uses two bounded
operators $A,C$ from $L^2(X,\mu)$ to this spectral space, with local rows
$a,b$ in the sense of `KPJointCellRows`. Suppose the quadratic form of
$T$ is $\langle Az,M_l Cz\rangle$, where $M_l$ is the multiplier above.
Let $p(x,i,t)$ be a jointly almost everywhere strongly measurable version
of $b(x)(i,t)\overline{a(x)(i,t)}$ on the cutoff $D$. If both rows have
square-integrable norms there, then

$$
\int_D \operatorname{diagonal}(T)(x)\,d\mu(x)
 = \sum_i\int_{\mathbb R} w_l(i,t)\left(\int_D p(x,i,t)\,d\mu(x)\right)dt.
$$

The proof evaluates the continuous pairing on the rows by cell
differentiation. The absolute value of the row product is bounded by half
the sum of their squared absolute values. Integration on the spectral space
followed by integration on $D$ proves absolute integrability. The bounded
weight preserves it, so Fubini gives the formula with the sum over lines.
Any additional constants in a spectral measure must be accounted for in
the factors or in the normalization of the operator.
