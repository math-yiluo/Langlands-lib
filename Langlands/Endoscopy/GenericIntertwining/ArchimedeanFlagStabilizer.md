# Two stabilizer tests on a complete flag

This is a derived form of the inducing representation hypotheses in the two comparisons of AGIKMS v3, Theorem 1.8.1. It applies to flags with distinct labels, irreducible unitary action on the zero Levi and split action of parameter $t$. The restriction `zeroCharacter` of `flagCharacter` records the scalar on the zero Levi.

For an ordinary return `ordinary_iff` requires $w(t)=t$ and invariance of this restricted character under `w.levi`. For a twisted return `twisted_iff` requires

$$
t\circ w_{\rm split}\circ\theta=t,\qquad
\lambda_0(w_{\rm Levi}(\tau(m)))=\lambda_0(m).
$$

Here the inverse twist sends the source split space to the target by $\theta$ and the source zero Levi to the target by `hτ.zeroMap`. The Weyl maps go back to the source. `actTwisted_split` first uses the image of a split exponential under the twist, then applies `actFull_split`. In both cases `equivalent_iff_zero_and_split` and the conjugation formula on the zero Levi give necessity and sufficiency for equivalence to the full pullback.

`ordinary_of_character` and `twisted_of_character` use sufficiency in the corresponding flag comparisons. Given `InducingDatum`, `FlagCharts`, `RealTrace` and `CuspidalJacquetExistence`, these yield a unique common normalized value and both equations of `FlagComparison`, including the equation with the carrying translation at the source. Neither test asserts that the inducing data are automatically fixed.
