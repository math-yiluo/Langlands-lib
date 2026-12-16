# Upper endpoint bound for a real discrete series of rank two

`RealDualExteriorSingleton` treats an irreducible admissible real discrete-series block of rank two with Langlands parameter given by the single induced block of complex character data $d$. Write $w$ for its weight, assumed at least two, and $e$ for its exponent. For any complex trace twist $c$ the block satisfies `DualExteriorUpper` in length one with
$$
u=e+w/2+c,\qquad v=e-w/2+c.
$$
The bound concerns the central support of the tensor with the shifted dual exterior power in every degree.

`DualExteriorSupport.subset` applies `realDualExteriorHead` to the identity on an irreducible block, which has no nonzero proper invariant subspace. In rank two `segmentQuotient_functional` on `isSegmentQuotient_self_zero` supplies the diagonal parameters $e+w/2,e-w/2$. Thus every supported multiset is obtained from the two shifted entries by subtracting one at the selected indices.

The lower entry has real part at most $\Re u-2$ even before any subtraction. The upper one is either $u$ or $u-1$. If every real part is at most $\Re u-1$, the upper index was selected and the exterior degree is positive. The value $u-1$ occurs once and the remaining value has real part at most $\Re u-2$. In degree one only the upper index can have been selected, so the remaining value is $v$. These are the clauses of `ExteriorUpperBound`.
