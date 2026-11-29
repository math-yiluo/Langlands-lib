# Multiplying descending products of simple coroot lifts

`orderedCorootProduct` multiplies the supplied simple coroot lifts in
decreasing index order. For coroot parameters \(x_i,y_i\), the coefficient
`corootProductFactor` is

\[
\prod_i b(x_i,y_i)\prod_{i+1<r} b(x_i,y_{i+1})^{-1}.
\]

`orderedCorootProduct_mul` proves the product formula when the central
coefficient homomorphism and the simple coroot relations are supplied.
Multiplying within the same coroot gives \(b(x_i,y_i)\). Interchanging
an increasing pair of neighboring coroots gives \(b(x_i,y_{i+1})^{-1}\).
Separated coroots commute.

The proof removes the smallest index. Its factor from the first ordered
product crosses the tail of the second one, acquiring a coefficient
only at the nearest index. Induction merges the two tails, and the
two smallest-index factors merge by the same-coroot relation.
Centrality brings the three coefficients together.

This is the group-product step of Banks, Levy and Sepanski,
*Block-compatible metaplectic cocycles*, §3, proof of Lemma 1,
printed p. 147 (PDF p. 17), expressed for supplied coroot lifts.
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
