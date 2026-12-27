# Splitting in orbital basis coordinates

Arthur, *A stable trace formula I. General expansions*, §1, (1.4) and §2, pp. 30–34, uses both ordinary orbital distributions and measures on rational classes. `IntervalIntegrals.splitting_iff` converts the splitting identity at every strict inclusion between the two normalizations. The identity in either normalization remains an input.

Write $y$ for an enlarged label of $M$, $b$ for its restriction, $k$ for its added class, and $x$ for an original label of an intermediate Levi $K$. Write $a_y$ and $a_x$ here for the nonzero orbital measure ratios. `orbital` is the ordinary adjoint restriction entry $R_{MK}(b,x)$ with identity on the diagonal. `weight` is the local weighted orbital integral $w_{MK}(k)$, using the unweighted integral of the unit at equal indices. Both vanish outside comparable pairs in the indicated direction.

`entry` proves that the measured local factor times the measured matrix entry is
$$
w_{MK}(k) a_y R_{MK}(b,x) / a_x.
$$
The proof uses the weighted matrix calculation at the ambient group, transports that calculation through the equality of source cases for an interior inclusion, and computes the diagonal entry directly. This cancels the scale assigned to the added places term by term. Distributing the sums and dividing the enlarged weighted integral by $a_y$ gives `BasisSplitting`, in which the original weighted integrals are divided by their own ratios. The conversion is reversible because the ratios are units.
