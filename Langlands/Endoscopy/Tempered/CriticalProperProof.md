# From the two proper sums to the component comparison

`criticalProper` first applies `SpectralExpansion.at_parameter` to the simple datum. Write $I$ for the invariant form, $R$ for the compression trace and $S$ for the stable form on a symmetric test. At any restriction to an admissible level with a matching family on the proper system, the two equalities of `at_parameter` give

$$
 I-R=L, \qquad I-(S-M)=E+M.
$$

Here $L$ is the proper Levi remainder, $E$ is the weighted sum over proper endoscopic data, and $M$ is the prediction. The proof identifies $R$ with `zeroR` by the trace assertion on the original discrete selection. Since `zeroS` is $S-M$, the residual equality gives the test criterion by choosing a sufficiently large level and using admissibility to obtain level matches. Conversely, use the given level and match for each test and cancel $I$.

For the grouped formulas, intersect the cofinal regrouping condition with the eventual level conditions, and take simultaneous level matches. Extend the proper index by `none` with original value zero and coefficient one. Replacing its value with the prediction gives exactly the assumed elliptic input. The sum with this index restored is $E+M$. The ordinary part of `levelComparison` gives the grouped expressions for both right sides. The descent implication now follows from `fibreComparison` and `sigmaApplication` with the given coefficient and component identities.

The sources for this specialization are listed in `CriticalProperStatement`.
