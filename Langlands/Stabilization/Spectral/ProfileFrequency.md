# Uniform approximation in the height frequency

The two estimates here are analytic inputs to the trace norm estimate at a
fixed label. They adapt the derivative argument in `HeightFourierRegularity`
and the compact profile argument in `TranslateProfileEstimate` to the
normalized frequency family.

`frequency_decay` integrates `fourier_le_heightBound` on the slice.
The smooth compactly supported test has integrable height derivatives of
every order. The product measure identity for the split coordinates gives
integrable majorants for their fibre integrals and makes the derivative
estimate applicable on almost every fibre. Integrating at a fixed $p$ gives
a bound for `frequencyMass` by a constant times $(1+\|p\|)^{-r}$ for each
natural $r$.

For `uniform_approximation`, first discard the case of a test vanishing almost
everywhere by using zero approximants. Write the test as the product of the
infinite factor and a finite weight. Shrink the finite stabilizer of the
weight to a compact open subgroup. Move the unitary character from the
representation to the normalized test by `translateSpace_characterTwist`.
The character logarithm vanishes on the compact finite level and on the
compact group at infinity. Both the normalizing character and the height
phase are therefore invariant under left translation by these subgroups.
At each base point the resulting test has the same finite invariance,
and its compact profile is a scalar multiple of the approximating profile.

For profile dimension growth of degree $d$ and a polynomial dimension bound
of degree $e$ on the chosen canonical subspace, use approximation of order
$2(de+2)$. Keep the finite weight unchanged. The resulting adelic tests are
integrable by `weighted_error` with an integrable majorant on the common
compact region of approximation. Their integral errors before normalization
decay at the stated order, and the dimensions of the translate spaces after
normalization grow at most as $(n+1)^{de}$, uniformly in the frequency.
