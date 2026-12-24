# Simultaneous twists and inversion under the integral

The proof of Theorem 10.6 in Arthur, *A stable trace formula I*, p. 144,
uses the inversion sum (6.6), p. 89, under the measures of §7, p. 98.
For `OrbitMeasure.Transfer` write $X$ for the stable label space, $Y$ for
the representation label space, and $\Delta$ for `factor`. Given functions
$b$ on $X$ and $I$ on $Y$, the two sums are

$$
  \operatorname{row}(I)(\phi)=\sum_\pi\Delta(\phi,\pi) I(\pi),\qquad
  \operatorname{column}(b)(\pi)=\sum_\phi b(\phi)\Delta(\phi,\pi).
$$

`Estimate.integral_eq` equates the integral of $b\operatorname{row}(I)$ on
$X$ with that of $\operatorname{column}(b) I$ on $Y$. Both are integrable.
`integral_weighted` and `integrable_weighted` allow the finite sum of the
columns with global factors as in (7.7), with these weights kept separate
from the Weyl ratios in the measures.

`regular` requires, at almost every relative twist for each inducing Levi,
that the two label maps are injective, that each row and column based there
vanishes outside the corresponding image on the other side, and that the
factor on simultaneous twists equals a matrix on the discrete indices.
These are explicit sufficient conditions. The estimate requires summability
of the original row and column series, strong measurability of both weighted
transforms, and absolute integrability on the product of discrete indices
and the twist space. With these hypotheses, reindexing each sum along the
appropriate injective map gives precisely the rows and columns of the array
$b(\phi_\xi)\Delta_{ij}I(\pi_\xi)$. `OrbitMeasure.Pairing` then applies.

This is a conditional integration lemma. Identifying the factors with
spectral transfer, verifying the hypotheses, and proving that the relevant
linear forms satisfy (6.6) are separate mathematical inputs.
