# Vanishing by maximality in the product order

`Langlands.Stabilization.Global.leadingOrbitSums` proves
`LeadingOrbitSumsStatement`. This is the finite positivity argument in
Arthur, *The Endoscopic Classification of Representations*, §3.5, printed
pp. 156–164, especially the leading terms of (3.5.8) and (3.5.11).
The equation for each index uses the sum over its localization fibre,
the product of the local factors, and the positive adjustment of each term.
There is no division by orbit size in the proof. A positive normalization
can be included in the adjustment.

Write $C_i$ for the sum of the real coefficients over the fibre at $i$.
Suppose some coefficient is nonzero. Nonnegativity makes the corresponding
$C_i$ positive. Among indices with $C_i>0$, `Finset.exists_maximalFor`
selects one whose weight is maximal in the pointwise order on places.

In this index's equation, a term with zero source sum or a zero local
factor vanishes. For any other term, the source is active and its weight
dominates the chosen weight place by place. Maximality gives the reverse
inequality, so the weights agree at every place. Each local factor is
then strictly positive real. In Lean the scoped order `ComplexOrder`
allows `Finset.prod_pos` and multiplication by the positive source sum
and adjustment to express this directly in $\mathbb C$.

The diagonal term has positive source sum and all its factors are nonzero.
Thus `Finset.sum_pos'` makes the entire left side positive, contradicting
its vanishing. This argument uses only the finite leading equations. It
does not derive them from a spectral distribution.
