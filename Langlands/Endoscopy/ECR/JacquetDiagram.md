# From the Jacquet diagram to a derivative packet

This module carries out the linear calculation in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Proposition C.4.1](https://arxiv.org/abs/2410.13504v3) and applies it in the discrete case. The hypotheses separate the one-step diagram, the stable factor calculation and the two endpoint transfers.

## Spaces and comparisons

`Spectrum.StableSide` presents a factor of order $a$ in a common complex space with a Jacquet operator $J$. Its starting vector represents the stable packet. Its divided derivative in degree $a$ is given by the image of the total formal derivative, and degree $a+1$ vanishes. The linear output map need only represent the specified combinations. `highest` uses the stable identity of its `ScalarDatum` to identify the degree $a$ result with the scalar times the image of the unweighted target packet.

`Spectrum.JacquetDiagram` includes the two sides and an ambient space with its own Jacquet operator. The orders $a,b$ of the factors count the selected copies on the negative and positive sides of $x$. The inputs include a bilinear transfer satisfying the order-one Jacquet identity, and these comparisons.

* Transfer of the starting vectors gives the full weighted source sum at $x$ in ambient input coordinates.
* The ambient divided derivative of each source occurrence in the total degree has the specified formal output $D$ on that label.
* Transfer of the unweighted target vectors, projected to the target and evaluated on the prescribed tests, gives the target distribution at $y+s_\psi$ multiplied by the component index. This accounts for the shifted and normalized convention of (ECR2).

The common spaces can accommodate changing ranks. The module assumes the comparisons directly and does not construct stable distributions, invariant spaces, Jacquet operators or transfer for actual groups.

## Calculation

The two counts add to the total number of selected copies. `JacquetDiagram.comparison` applies `DividedTransfer.Compatible.highest`, uses `StableSide.highest` and extracts the two scalars by bilinearity. The source equality turns the ambient derivative into the sum weighted at $x$. At the target `support_shift` and `distribution_shift` give the unnormalized sum at $y$. This proves `SplitComparison` with the product of the two scalars.

In `SignOccurrence.PacketDerivative.ofDiagrams`, discreteness makes the set of occurrences of the chosen block a singleton. Both factors therefore have order at most one. `supported_of_small` eliminates their scalars, and `PacketDerivative.ofSupported` gives the formal derivative identity. This last step uses separation of the target characters, the packet pairing assumptions, the block change and the even orthogonal twist hypotheses. The maps on occurrence vectors are the projections associated to the specified single block change.
