# The scalar and relative split parameters of the Harris Levi quotient

The relative logarithm on the line stabilizer is the logarithm of its line magnitude minus the logarithm of its absolute similitude scale. It is an additive character by the compact-picture covariance identity. It vanishes on scalar points and equals \(t\) at the split exponential with parameter \(t\).

Applying the block-diagonal retraction to the split exponential gives `harrisRealLeviSplit`. Its parabolic projection has line component \(e^t\) and identity in the remaining components. The formula for \(e^{t+u}\) and the fibre identity of the retraction give multiplicativity. Since the line component is abelian, the images commute with the block-diagonal Levi image. `HarrisRealLeviCharactersStatement` records the relative parameter and commutation of this continuous homomorphism.
