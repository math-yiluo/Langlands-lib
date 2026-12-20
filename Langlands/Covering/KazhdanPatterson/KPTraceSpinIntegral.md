# Real triangular integral comparison in every dimension

Let $T(a,y)$ be the upper triangular matrix with positive diagonal $a$ and
entries $y$ above it. Let $s(z)$ be the normalized continuous spin lift of
the polar factor of $T(a^2,z)$ and $U(z)$ its Clifford unit. Write $W(x)$ for
`triangularWeight 2 x`. Use Lebesgue measure in all upper entries.

The theorem `integral_spinTriangular_weighted` takes a measurable integrable
complex function $F$, a continuous compactly supported complex function $J$
and a real-linear functional $p$ on the Clifford algebra with complex values.
Suppose that

$$p(U(z)) F(y)=\sqrt{W(u^2)}\,J(z)$$

whenever $T(a,y)$ and $T(a^2,z)$ have singular frames for $u$ and $u^2$
respectively with $u^2$ strictly increasing. Then

$$p(1)\int F(y)\,dy=\int J(z)\,dz.$$

In `integral_spinTriangular`, $p$ takes the Clifford scalar coordinate.
The coefficient in the hypothesis is then `realSpinTrace` and the two
integrals are equal.

## Proof

Induct on the matrix size. At size zero the measure is a point mass, the
spin lift at the origin equals one and the empty weight equals one. For the
induction step, `realRowAverage` integrates over the first row, with Fubini
justified by `measurePreserving_realMergeRow`. The left average remains
measurable and integrable. On the right, project the compact support in
product coordinates onto the row to bound the integration domain and onto
the lower entries to bound the support of the average. Continuity follows
from the continuous parameter integral on the compact row projection.

For a pair of lower blocks with matching simple spectra, apply
`integral_spinRow_weighted` to the two first rows. This leaves the spin
coefficient at the zero row. By `IsSpinTriangular.zero_row` its unit is the
image of the lower spin unit under the Clifford algebra inclusion. Composing
$p$ with that inclusion therefore gives exactly the induction hypothesis
for the smaller matrices, and this composition retains the value at one.
