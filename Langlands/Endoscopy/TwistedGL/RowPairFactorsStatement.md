# Pair factors of the row quotients

`RowPairFactorsStatement` spells out the factor comparison in Step 3
of AGIKMS, Theorem 3.4.2, p. 76, for the Rankin–Selberg conventions of
`NormalizedIntertwining.NormalizingFactor`. This is a derived assertion
for general strictly decreasing rows. It uses only the description of
each row representation as a Langlands quotient.

Let \(J_i\) be an irreducible quotient of the normalized product of
\(\delta_{ia}|\det|^{v_{ia}}\), with irreducible admissible tempered
\(\delta_{ia}\) and strictly decreasing real \(v_{ia}\) in each row.
Fix the additive character and its self-dual Haar measure throughout.
For any rows \(i,j\) and any complex \(z\), put
\(z_{ad}=z+v_{ia}-v_{jd}\). With \(P\) the reciprocal local L-polynomial
and \(q\) the residue cardinality, `HasRefinedPairPolynomials` says
\[
 P_{J_i,J_j^\vee}(q^{-z})=\prod_{a,d}
 P_{\delta_{ia},\delta_{jd}^\vee}(q^{-z_{ad}}).
\]
The second conclusion is the corresponding equality
\[
 \epsilon(z,J_i\times J_j^\vee,\psi)=\prod_{a,d}
 \epsilon(z_{ad},\delta_{ia}\times\delta_{jd}^\vee,\psi).
\]
Both equations quantify over certificates of the indicated factors.
The minus sign in the shift comes from the smooth dual of the second
member. The products do not depend on the order used to present this dual.

For a permutation of whole rows one uses the polynomial identity at
\(z=s_i-s_j\) and \(z=1+s_i-s_j\), and the epsilon identity at
\(z=s_i-s_j\). Multiplication over inversions then compares both parts
of the normalizing factor separately, even at zeros of a polynomial.
The epsilon identity fixes the scalar in the operator comparison.
