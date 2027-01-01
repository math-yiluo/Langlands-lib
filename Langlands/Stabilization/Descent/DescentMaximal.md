# The maximal term at the new cost

`DescentMaximalStatement` combines the strict bound and the exceptional
calculation in Mœglin–Waldspurger, vol. 2, VII.5.9, pp. 830–832, and
VII.9.7, pp. 931–932, in the induction order of VI.5.8, pp. 703–704.
The component bounds come from vol. 1, III.6.1–2, pp. 376–382.

For `Nonsaturated n T`, each component of the second diagram must have a
scale profile with zero cost or a reduction whose total dimension is at
most $n$ and which fails at least one saturation condition. These conditions
are equality of the total dimension with $n$, a single orbit of cycles,
period one, equality of the indicated stabilizers and a full configuration.
If $n>0$, these component hypotheses imply `inductionBound T < n`.

Consider a presentation selected at cost $n$ and an auxiliary calculation.
The auxiliary dimension equals $n$ and is positive. The `Remainder`
consists of finite weighted rows with the component hypotheses above.
`Calculation.Inputs` includes centre compatibility, the two expansions
of `NonstandardCorrection` for the remainder with any proof of its strict
bound, the two localizations, stability, finite slices, connectedness and
separation conditions, orbital transfer and the product identities for the
auxiliary tests. The lifting argument cited at the end of VII.9.7 is
vol. 1, III.7.7, p. 408, after (4). Connectedness makes descent onto
the distinguished rational branch surjective. One can arrange vanishing
on the other branches. Here the trivial component groups, separation
and product test hypotheses allow this isolation in the transfer formula.

Write $L$ for the auxiliary data and $C$ for `L.constant` in $\mathbf C^\times$,
representing $C(\widetilde G)$. For an auxiliary test $t$, let $m_1(t)$
and $m_2(t)$ be the stable unipotent evaluations on `L.first t` and
`L.second t`. Each `Chart.value` multiplies the evaluation on the class
of the test by the product of the local Haar volumes of the chart's
reference sets, using `R.D.dg` and `R.D.dh` respectively.
In VII.9.7 (2), p. 932, the discrepancy is
$$
X(t)=m_2(t)-m_1(t).
$$
The individual maximal term in the preceding display is
$C|W^{\bar H}|(m_1(t)+X(t))$. In `Smaller.total` the Weyl order
$d_p$ of this term cancels against the $d_p$ in the denominator
$d_p|\operatorname{Fix}(p)|$. At the exceptional parameter `L.z` the
normalized fibre is a singleton and $\operatorname{Fix}(p)=\{1\}$.
Thus the parameter identity after (2), expressed by `Corrected` at
this parameter $z$, is
$$
A^{\mathcal E}(z)([t])=A(z)([t])+C X(t).
$$

Assume comparison at costs strictly below $n$ and the host conclusions
available before cost $n$. The result gives the strict bound on every
remaining row. If the distinguished occurrence is realized, it gives the
corrected identity, $X(t)=0$ for every test and correspondence for
the selected presentation. If the auxiliary system satisfies
`CoversParticular`, it also constructs the `Exceptional.Conditions` needed
for the auxiliary case of factorization.

The explicit implication premises are the rank, bound and strictness
statements, `DescentCoverageStatement`, `NonstandardCorrectionStatement`
and `NonstandardTransferFormulaStatement`. The result still requires the
component reductions, the geometric expansions and the indicated transfer
inputs for the calculation.
