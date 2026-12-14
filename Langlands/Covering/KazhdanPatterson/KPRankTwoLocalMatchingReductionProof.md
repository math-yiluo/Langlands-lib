# Local trace comparison from orbital transfer and power integration

`kpRankTwoLocalMatchingReduction` proves `KPRankTwoLocalMatchingReductionStatement`. The three hypotheses supply geometric transfer, good regular support, and integration of power fibres on rational tori. The trace calculation uses the character identity already present in `IsKPCharacterLift`.

Write $p$ for the covering projection, $\widetilde\mu$ for the covering Haar measure and $\nu=p_*\widetilde\mu$. The projection is proper and surjective, so $\nu$ is Haar. Let $a>0$ satisfy $\mu=a\nu$ for the given linear Haar measure, and put $d=|n|_F$. The degree factor in `kpCharacterLiftConstant` for rank two and determinant parameter zero is exactly $d$. Characteristic zero and $n>0$ give $d\ne 0$.

Take the linear test supplied by geometric transfer. `characterLocalIntegrability` and `kpCharacterLocalIntegrability` give densities $\theta$ and $\Theta$ representing the two traces. Compact support and continuity of the tests ensure integrability of the products. Uniqueness of local character values gives conjugation invariance and, on the cover, the genuine transformation law. `rankTwo_good_regular_power` and vanishing at elements that are not good give the required support. Every root of a regular power is regular, so uniqueness also identifies the linear values in the lift formula with $\theta$ on the entire fibre.

`RankTwoMatching.integral_transfer` now gives

$$
d\int \widetilde f\,\Theta\,d\widetilde\mu
 = d^2\int \theta f\,d\nu.
$$

Converting the last integral to the given linear measure and cancelling one factor of $d$ gives the scale $a/d$ multiplying the covering trace. It is fixed before the choice of test.
