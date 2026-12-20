# Ordinary splitting by parabolic descent

`ordinarySplitting` proves [OrdinarySplittingStatement](OrdinarySplitting.md).
Fix an intermediate Levi $L$. The product integral hypothesis identifies
$J_{V_1\cup V_2}^L$ with the total of the two admissible height blocks.
Choose one regular displacement for the root arrangement of $L$ by
`SplittingFaces.nonempty`. With this choice, `HeightBlock.total_split`
expresses the integral as a sum over pairs of flats. Each coefficient
multiplies a face integral from each block.

Group the two face values together and apply `LeviRootRow.sum` to
reindex by Levi pairs. It suffices to compare the products for pairs
$(A,K)$ with $d_M^L(A,K)\ne 0$. By `LeviSpaces.d_ne_zero_iff`, both
$A$ and $K$ lie below or equal to $L$. The row lemmas `mem` and `coeff`
then put their flats in the arrangement and identify the spectral
coefficient with this nonzero determinant. Thus `SplittingFaces.faces`
gives faces with spaces exactly $\mathfrak a_A$ and $\mathfrak a_K$.
The two `Descends` hypotheses replace the first integral by $J_{V_1}^A$
and the second by $J_{V_2}^K$. This yields

$$
J_{V_1\cup V_2}^L = \sum_{A,K} d_M^L(A,K) J_{V_1}^A J_{V_2}^K,
$$

which gives `SplitsOn` since $L$ was arbitrary.
