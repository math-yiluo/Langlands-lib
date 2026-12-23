# Good summands and nonzero exponents

`WeightModel` isolates the compactness calculation behind the component comparison for a [positive presentation](PositivePresentation.md). On the Weil group the operators must be $|w|^s M(w)$ with the $M(w)$ in one compact set. Only preservation of zero is required of the other operators. For the positive and negative summands the compact sets are obtained by taking the matrix image and the inverse transpose image of the compact closure of a bounded GL parameter. Family conjugation preserves the Weil subgroup.

`WeightModel.no_good` assumes a nontrivial invariant norm and $s\ne0$. A nonzero intertwiner $T$ from an irreducible representation has invariant kernel and hence is injective. Take a linear left inverse $L$. The action of $w$ on the source is now $|w|^s LM(w)T$. If the source admits an invariant nondegenerate bilinear form $B$ of either parity, invariance gives
$$
 B(LM(cw)Tx, LM(w)Ty)= |w|^{-2s} B(x,y).
$$
Here $cw$ denotes the conjugate Weil element. The left side is bounded by continuity on the product of two compact sets. Powers of a Weil element or its inverse make the scalar on the right arbitrarily large. This forces every value of $B$ to vanish, contradicting nondegeneracy on any nonzero vector.

`PositivePresentation.good_image` applies this calculation to the two families of projections. Any irreducible summand with the prescribed invariant form lands in the residual space. `unbounded` separately rules out a bounded total parameter. Projecting the total action onto one positive factor and then undoing its bounded matrix gives an unbounded scalar on a chosen coordinate. With bounded total action this would again be a continuous function on a compact set.

These are internal linear algebra consequences of the positive-exponent decomposition used in Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 43–45, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §2.5, pp. 32–33. They do not construct an inducing parabolic or identify its representations.
