# Chamber signs and the orientation of a signed permutation

For an integral weight $e$, `weightOrientation` multiplies the factors of `ProductRealSignProduct` over the coordinate coroots of the frame. Let $C$ be a chamber, with strictly increasing nonnegative weights and with positive weights required in type C. Write $w=(\sigma,b)$ for a permutation and a sign choice on the original coordinates.

`Chamber.weightOrientation_exponent` gives

$$
  \operatorname{weightOrientation}(C.\mathrm{exponent}(w))
    = \operatorname{flips}(w)^{N_O\bmod 2}\operatorname{sgn}(\sigma).
$$

This is `orientation w`, the same factor as in `denominator_act` in `ProductRealDenominator`. For integers $x,y$ of distinct absolute values, `chamberFactor_pair` checks the signs of $x+y$ and $x-y$ by integer inequalities. The product of the two factors is negative exactly for $|x|<|y|$. Applied at $j>i$, this condition is $\sigma^{-1}(j)<\sigma^{-1}(i)$ since the absolute values are the chamber weights at the inverse images. The product over $i<j$ is reindexed by `Equiv.Perm.finPairsLT`. Induction by transpositions identifies `signAux` with the permutation signature, which is invariant under inversion. In type C the additional long root at each coordinate contributes its flip because the unflipped weight is positive. In type D this part of the product is empty, even when one coordinate is zero.

For a compact Cartan with a positive system, `IsConnectedRealPoints` and independent frame forms, `Frame.parameterSign_exponent` now gives the dimension sign times `orientation w` by `Frame.weightForm_sign_product`. This calculation applies to **all** signed placements as a statement about weights. It makes no assertion that these placements belong to the real Weyl group.
