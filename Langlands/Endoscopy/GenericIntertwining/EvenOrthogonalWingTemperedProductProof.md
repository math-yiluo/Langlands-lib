# Products of normalized Weyl operators for split even orthogonal groups with a wing

`evenOrthogonalWingTemperedProduct` proves `EvenOrthogonalWingTemperedProductStatement`.
This is the case of AGIKMS v3 (arXiv:2410.13504), Proposition 1.7.2, for split
`SO_{2m+2}` with a wing in the initial flag and a tempered Levi parameter for
`π_{s₀}`. The statement assumes multiplicativity of Arthur's normalized operators
on parabolics with the given Levi.

The proof applies `evenOrthogonalWingTemperedProduct_of_inputs` from
`EvenOrthogonalWingTemperedProductReduction` to two theorems.
The wing case of `evenLeviScalar` realizes the given pairs and splitting by a
parameter `J₀` whose torus character describes the action of `y(-1)` on `π_{s₀}`.
The unramified twist leaves this action unchanged, so
`evenOrthogonalArthurCorrectionProduct` applies to `π` and `J₀`.
Since the factors depend only on the pairs and splitting, the resulting product
identity holds for the original parameter `J` as well.
