# Lowering the determinant order by integral row operations

`Langlands.RootValuation.rowReduction` proves `RowReductionStatement` from
[`OrbitIntegrality`](OrbitIntegrality.md). Write $u$ for the power series
parameter and also for its diagonal image in $K[[u]]^I$. We induct on the
order of the determinant, allowing both the matrix and the subring to vary.

## Saturation

`parameterSaturationSubring A hX` equips `parameterSaturation A` with the
subring structure inherited from the product. Here `hX` says $u\in A$.
If $u^m b,u^n c\in A$, then
\[
 u^{m+n}(b+c)=u^n(u^m b)+u^m(u^n c),\qquad
 u^{m+n}bc=(u^m b)(u^n c).
\]
Negation preserves a witnessing exponent. Exponent zero gives
`mem_parameterSaturation_of_mem` and `le_parameterSaturationSubring`.
The membership equivalence `mem_parameterSaturationSubring` holds by
definition. Adding the two witnessing exponents of an element in the
iterated saturation proves one inclusion in `parameterSaturation_idem`.
Exponent zero gives the reverse inclusion.

## One step

Suppose $\det B$ has order $d+1$. Taking constant coefficients commutes
with the determinant, so the constant matrix $D$ is singular. In
`normalizedRelation`, `Matrix.exists_vecMul_eq_zero_iff` gives a nonzero
row vector $v$ with $vD=0$. Choose $i$ maximizing the multiplicative
valuation of $v_i$ associated to $R$. By `ValuationSubring.valuation_le_iff`,
every $v_j$ is an $R$-multiple of $v_i$. Since some $v_j$ is nonzero,
$v_i\ne 0$. Thus $c=v_i^{-1}v$ satisfies $cD=0$, $c_i=1$ and $c_j\in R$
for every $j$. The nonzero coordinate supplies the index needed to take a
maximum even though the statement allows an empty index type.

In `divideRelation` each entry of $\sum_j C(c_j)B_j$ has zero constant
coefficient, where $B_j$ denotes row $j$ and $C$ embeds constants. By
`PowerSeries.X_dvd_iff` the sum is $uw$ for a row $w$ of power series.
The sum lies in $A$ because $A$ contains the rows and the diagonal constants
from $R$. Hence $w\in A^{\mathrm{sat}}$.

`reduceRow` forms $M$ by replacing row $i$ of $B$ by $w$. The other rows
already lie in $A$. By `Matrix.det_updateRow_smul` and
`Matrix.det_updateRow_sum`,
\[
 u\det M=\det\bigl(B[i\gets uw]\bigr)=C(c_i)\det B=\det B.
\]
Consequently $[u^n]\det M=[u^{n+1}]\det B$ for every $n$. In
`unitLeadingTerm_of_X_mul` this gives order $d$ with the same leading
coefficient, including its nonvanishing and the membership of both it and
its inverse in $R$.

## Induction

At order zero we take $B$ itself. In the successor case we apply the
induction hypothesis to $M$ over $A^{\mathrm{sat}}$, which still contains
$u$ and the diagonal constants from $R$. Idempotence puts all rows of the
result in $A^{\mathrm{sat}}$ and finishes the proof.
