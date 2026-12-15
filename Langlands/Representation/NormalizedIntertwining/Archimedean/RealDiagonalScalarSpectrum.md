# One string for a finite scalar block

`RealDiagonalScalarSpectrumStatement` concerns a finite-dimensional real block
whose diagonal matrix units in an involutive frame all act by the scalar $a$.
Write $b=\operatorname{Re}(a)+(n-1)/2$. Tensor the block with a coefficient
having `RealDiagonalWeightBasis` in that frame for the counts $c$ and bound $m$.
After a shift by $s$, each parameter in the central support gives a string of
real parts starting from $b+\operatorname{Re}(s)$, with a decreasing (weakly)
weight correction satisfying the count bounds. An unchanged copy of the base
string supplies the second string in `RealDiagonalTensorSpectrum` with gap zero.

This is the scalar counterpart of the paired estimate for the translation
argument. `realDiagonalScalarSpectrum` uses `finiteLieSupportQuotient` to realize
the character on a nonzero quotient. In the specified frame,
`matrixLeviLowestWeight` gives a diagonal covector with weakly increasing real
weight. Its pullback detects some pure tensor with second factor a weight basis
vector, since these tensors span. Evaluating on each diagonal unit identifies
the covector weight as $a$ plus that basis weight. Subtracting $\rho$ gives
the normalized parameter. `realDiagonalShiftedSupport_eq` transfers the multiset
back to the original coordinates. Reversal puts it in descending string order
and preserves both the sum and the negative weight budget. The added string
has zero correction.
