# Local constant values from Fourier vanishing and test pushforwards

These three lemmas give a way to recover local values when the nilpotent annulus in the fixed algebra is empty.

## Fourier inversion near zero

On a proper ultrametric normed additive group with the stated countability and exhaustion hypotheses, `HasBoundedCosetSpectrum` means that for some compact open additive subgroup $L$ the Fourier transform of a distribution $D$ vanishes on the indicators of all cosets $x+L$ with $\lVert x\rVert$ sufficiently large. `hasLocalValue_zero_of_boundedCosetSpectrum` proves that $D$ is a constant multiple of additive Haar near zero.

Choose a closed ball subgroup $M$ containing $L$ and the exceptional bounded set. Each coset outside $M$ is a union of small cosets with vanishing evaluations, so `latticeCosetTest_eq_zero_of_le` gives vanishing on its indicator. On the coset $M$ itself the evaluation determines a scalar $c$. The coset span lemma now identifies the transform with $c\delta_0$ on $M$-invariant tests. The annihilator $J$ of $M$ is open with annihilator $M$. The Fourier transform of $c\delta_0$ has constant density $c$. Applying `exists_fourierRestrictionDensity_reflect` gives the constant density on $J$, including the inverse normalization factor for Haar measure.

## Transfer through descent

`hasLocalValue_tensor_ofMeasure` passes a local value to the product with a measure by evaluating the second factor first and applying Fubini to the test function.

`hasLocalValue_of_testPushforward` passes a local value of the pulled-back distribution to the image point, using the cutoff argument of `pushforwardLocalDensity`. Push forward the indicator of a compact clopen neighborhood inside the source neighborhood. Its value $a$ at the image point is nonzero by positivity of measure on open sets. On the open fiber of $a$, multiply a target test by the cutoff after pulling it back. The defining integral identity for test pushforward shows that the resulting test pushes to $a$ times the target test and has integral $a$ times its integral. The source identity and cancellation of $a$ prove the target identity with the same local value.
