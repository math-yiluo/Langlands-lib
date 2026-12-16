# Stable factors of order zero and one

For a single selected occurrence in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Proposition C.4.1 and Corollary C.4.2](https://arxiv.org/abs/2410.13504v3), the two endoscopic factors have orders zero and one in some order. The signed twisted calculation in these degrees admits a direct positivity argument. It gives the normalization needed for the discrete reduction of §5.2.

## Sign and multiplicities

The formal derivative `DerivativeRank.coeff` is obtained by reading a power of an endomorphism on natural multiplicities in the target coordinates and dividing by the factorial. At either small order this factorial equals one. Given `TwistedJacquet`, injectivity of transfer on stable vectors identifies the ordinary sum with $\varepsilon$ times the target packet. Suppose the target is nonempty and multiplicity-free and $\varepsilon=\pm1$. Evaluating at one target label gives a sum of natural numbers equal in $\mathbb C$ to $\varepsilon$. If this were $-1$, adding one and using injectivity of the natural cast would give a natural successor equal to zero. This proves `TwistedJacquet.positive_sign`.

`stable_small` concludes that the sum is simple by evaluating the unweighted target packet on and off its labels. The resulting `StableDerivative` has scalar one. The argument does not require integrality in degree two or the general highest derivative theorem. It does not deduce individual vanishing in the next degree.

## Construction for the ordinary comparison

`Spectrum.SmallFactor` uses the two packet sums in an invariant `StableSubspace`. It assumes the twisted signed equality for the transferred sums and vanishing in the next degree. In the application these come from (ECR1) and the twisted general linear calculation, with the identity in degree zero. The structure records the sign alternative uniformly in both degrees. It does not assert that the target parameter is obtained by any particular change of blocks.

`diagram` reads the next degree on the whole label set. `scalar` eliminates the sign, `datum` gives the associated scalar datum with scalar one, and `normalized` expresses the transferred equality with that value. `side` is a stable input for the ordinary Jacquet diagram. Its terminal vector equals the given unweighted target sum in the stable subspace by `finish_eq`.
