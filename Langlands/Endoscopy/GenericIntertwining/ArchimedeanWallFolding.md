# Products of shifted real character densities

For the unnormalized wall integrals of AGIKMS, Appendix A.6, p. 151, a calculation after refinement can give several real character factors for a single Weil block. This internal calculation compares the resulting scalar functions on punctured neighborhoods. Write $R_p$ for `realPair p` and $C_k$ for `inducedPair k`.

`splitDensity k p q` is $R_p(z+k/2)R_q(z-k/2)$. If $k+p+q$ is odd, `splitDensity_eq` identifies this product with $C_k(z)$ near every complex point, with the center removed. Here $k$ is a natural number and the parities belong to $\mathbb Z/2$.

`tensorDensity m n p q r s` multiplies the split factors of index $m$ at $z+n/2$ and $z-n/2$, adding $r$ to both parities in the first factor and $s$ to both in the second. For $m+p+q$ odd, `tensorDensity_eq` identifies the result with
\[
 C_{m+n}(z)C_{|m-n|}(z)
\]
in the same punctured sense. There is no parity condition on the second pair. Both formulas allow zero indices. They concern the densities and do not construct representations with these parities.

For a positive first index the respective identities follow from `RealSwapGamma.realPair_mul_of_induced` and `RealSwapGamma.realPair_tensor_of_induced` near $i$. The sign spectrum supplies meromorphy, which is preserved by the translations and products. The difference therefore has infinite order everywhere by the identity theorem. For index zero, punctured nonvanishing of the even sign density permits cancellation of the sine and cosine in `realPair_even` and `realPair_odd`. This gives $R_0R_1=C_0$ there. In the tensor case the two translates of this identity suffice by polynomial multiplication. The lemma `shift_punctured` justifies substitution by any affine function with nonzero slope.
