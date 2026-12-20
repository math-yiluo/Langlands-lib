# Affine restriction of the rapid estimates

`kpRapidHilbertSchmidt_comp_affine` pulls a rapid Hilbert–Schmidt family back under $x\mapsto a+Lx$ for any injective real linear map between finite-dimensional normed spaces and any translation. Choose a linear left inverse $R$ of $L$. Then

$$
1+\|x\|\le (1+\|Ra\|+\|R\|)(1+\|a+Lx\|).
$$

This follows by applying the operator norm bound to $x=R(a+Lx)-Ra$. Raising the rearranged inequality to the nonpositive powers used in `kpRapidHilbertSchmidt` preserves rapid decay with a change of constants. The map is continuous by finite dimensionality. Applying the result to the integrated kernels gives `IsKPRapidAtLevel.comp_affine`.

`IsKPRapidAtLevel.of_normalizedBlocks` starts from `HasKPNormalizedBlockOrbits` and assumes unitarity at infinity, commutation at the chosen level, bounded recovery on fixed vectors, and a strongly continuous isometric kernel action with individual smoothing for Haar measure or finite-dimensional fibres. The Fourier conversion and the smooth half weight in `KPInfiniteInducingScalar` give the hypotheses of `IsKPRapidAtLevel.of_infiniteBlocks`. The linear map `kpBlockFourierFrequency` for the inverse change of variables $\xi=(-2\pi)^{-1}a$ gives the bound in the ordinary imaginary determinant parameters $a$.

For a shape $B$ with block sizes $d_i$, `IsKPRapidAtLevel.fixedCentre` restricts any such bound to $a+x$ with $\sum_i d_i x_i=0$ by applying the affine estimate to the inclusion of `IntervalCentreSpace` with all lengths one. The conclusion concerns each translate separately. It supplies no uniformity in the translation or across inducing representations.
