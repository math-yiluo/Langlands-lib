# Archimedean Haar scaling on the inversion radical

`integral_inversionRadical_inv_leviConj` computes the change of variables
\(n \mapsto L^{-1}nL\) in the entry-product measure on the inversion radical,
where \(L\) is the embedding of a target Levi element. For an inverted pair
of target blocks \(i<j\), the \((i,j)\) component changes by
\(X \mapsto L_i^{-1}XL_j\). Its pushforward factor is
\(|\det L_i|_F^{N_j}/|\det L_j|_F^{N_i}\).
`inversionConjugationFactor` multiplies these numbers over all inverted pairs.

The proof groups scalar entries into rectangular blocks by a
measure-preserving coordinate equivalence. The formula for the Levi action in
radical coordinates reduces the pushforward to the product of the rectangular
pushforwards. Applying the product-measure scaling rule gives the displayed
factor and hence the change of variables for the integral of a continuous
function.
