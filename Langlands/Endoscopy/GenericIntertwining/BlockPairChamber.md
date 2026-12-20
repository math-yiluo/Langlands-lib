# The two-block integral inside an adjacent exchange

The reduction in AGIKMS v3, §§2.1–2.3 uses the maximal case inside a larger Levi. This module carries out the parameter and scalar part of that step for nonarchimedean GL. The input for the maximal case is `TwoBlockCoefficientStatement`, the signed integral formula corresponding to the proof of Lemma 2.2.1 on p. 39.

`Realized` requires a single real bound beyond which, at each parameter in the inversion chamber, there exists an actual intertwining integral satisfying the coefficient equation on every section. `IntegralComparison.realized` takes the maximum of the bound for the equation and the bound from a tempered integral presentation. In particular it makes no assertion of a regular choice of the integral as the parameter varies.

`hasCoefficient_twoBlocks` first applies the formula to the cut after the first block, using the singleton inversion set to read off the dual polynomial. The shape with sizes $m,n$ equals the shape cut at $m$ in rank $m+n$. Transport along this equality places the result in the model used by the pair slice.

For $j=i+1$, `adjacentPairBlocks_apply_heq` identifies the two representations of the merged factor with the original blocks at $i,j$. Thus the irreducibility and temperedness assumptions transfer, as do the pair factors and the polynomial for the contragredient pair. `realized_pair` uses constant two-by-two tables, since only the entry $(0,1)$ occurs. It gives the integral and equation for the pair whenever the two pair Jacquet families are given with the stated inducing functional and its tensor transport. `Chamber.pair` and `pairGamma_adjacent` identify the inequality and the product of gamma factors at the restricted parameter using $z_0=s_i$ and $z_1=s_j$.

These results concern the pair. Passage to the ambient Jacquet functionals requires a separate comparison.
