# Separating the fixed Weyl contributions

`kpCellWeylBalance` proves `KPCellWeylBalanceStatement`. The proof uses
one truncation formula for each cell integral and then separates the
remaining discrete terms by their outside traces and determinants.

## Passing to the affine limit

`ScaledLineRows.integral` writes the scaled diagonal integral as a sum of
integrals weighted by the mixed word. Including the exterior rows changes
this expression by a quantity tending to zero by `lineRowTruncation_tendsto`.
For sufficiently large cutoffs the resulting rows agree almost everywhere
with the prescribed affine and paired pole formula. Their integrability
thus gives a `DiagonalExpansion` for this formula. With denominator one,
`DiagonalExpansion.lineAsymptotic` yields `KPCellLineRows.lineAsymptotic`.
The point mass subtracted from $F$ in this limit is
$P(l)=\pi\sum_i\operatorname{word}(l,v_i(0))c_i(0)$.
Write $Q$ for the corresponding mass for $G$.

The second line asymptotic can be multiplied by $n$, including its slope
and limiting line trace. Put $L=T-(B-(P-nQ))$. For each word the difference
$$
  (L + (F-P)) - (0 + n(G-Q))
$$
is $F-nG-(B-T)$, so subtracting the slope from the hypothesis gives limit
zero. Applying `compare_of_cutoff` with the constant families $L$ and $0$
shows $L$ is the difference of two line traces.

## Cancellation on fibres

`KPCellLineRows.atom` gives a discrete expansion for each scaled point
mass. Unitarity gives a uniform bound for each word at zero, and the pole
hypothesis supplies summability of the numerators there. If $t$ is the
discrete part of $B$, subtracting $B-t$ from $T-(t-(P-nQ))$ gives $L$.
Consequently $T$ is a line trace exactly when the discrete sum
$t-(P-nQ)$ is a line trace.

For such a sum `KPDiscreteWordSum.lineTrace_iff` uses
`KPDiscreteWordSum.moment` on each fibre containing a nonzero coefficient.
That coefficient supplies a Hermitian representative at every outside
place. All other fibres have identically zero coefficients. Conversely,
regroup the absolutely convergent sums by the full trace and determinant
system. Each word is constant on each fibre, so vanishing coefficient
sums make every word sum zero. This proves sufficiency and gives the
signs $e_k$, $-\pi c_i(0)$ and $n\pi d_j(0)$ for the three families.
