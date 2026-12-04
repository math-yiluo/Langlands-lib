# Weights in the descending interval contour calculation

At the stage with \(r\) intervals and \(t\) distinguished singletons, the
contour integral is taken over the interval centres. The \(r\) centres satisfy
one nonzero rank-weighted central equation, from the fixed central character
in \(X(M)\) (Mœglin–Waldspurger, §II.1, p. 644). The contour \(V(p)\) therefore
has dimension \(d(p) = r - 1\) (§II.2, p. 646). The Library's
`finrank_intervalCentreSpace` computes this dimension for positive lengths and
ranks. `intervalContourWeight r t c` is the coefficient
\(c\,(2\pi)^{-(r-1)}/(r-t)!\), where \(c\) is the regularized reversal
constant. This is the normalization \(c_{p,t}\), with exponent \(-d(p)\), of
the display at the start of §III.6, p. 659 (PDF p. 56).

`intervalContourWeight_stationary`: for \(0 < t \le r\), the stationary branch
divides the coefficient by the number \(r-t+1\) of possible marks. This gives
the coefficient with \(t\) lowered by one.

`intervalContourWeight_residue`: in the residue branch the moved singleton joins
a later interval, so \(0 < t < r\). The number of intervals and the contour
dimension both drop by one. For \(c \ne 0\), the factor \(2\pi\) from the contour
integral and the scalar ratio \(c'/c\) give the coefficient with \(r\) and \(t\)
lowered by one and the new reversal constant \(c'\).

`tsum_singletonContourMove_reindex` applies the equivalence between the two
contour branches and the new interval partitions with one interval marked. It
fixes the entire inducing multiset. This is the combinatorial bijection of
p. 663, after the first \(t-1\) singletons are fixed.

The weight and reindexing identities are the summation step in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §III.6, p. 659 and
pp. 662–664 (PDF pp. 56 and 59–61; `moeglin-waldspurger-1989-residual-spectrum`).
Identifying the individual contour integrals with the indexed terms is an
analytic input to this step.
