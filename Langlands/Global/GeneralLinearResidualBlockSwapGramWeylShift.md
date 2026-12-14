# The two-block Gram integrals for individual Weyl classes

`blockSwapGramWeylIntegrand` is the summand under the Fourier and compact integrals in `exists_integral_compactHeightWavePacketGram_coordinates` for the two-block source line and the reversed target shape. The scalar `cJ` is the target measure normalization, allowed here to be any complex scalar. The representative, conjugation and retraction appear as arguments.

For a lift of the block swap with the required conjugation and retraction, `blockSwapGramWeylIntegrand_swap` uses `blockSwapGramIntegrand_eq_contourWeight` to express this function as `cJ` times the Gram line value of the weight times the Levi pairing. For a lift of the identity with equal block sizes, `blockSwapGramWeylIntegrand_one` uses `blockSwapIdentityIntertwiningOperator_eq` to replace the operator by the original section. The transported parameter formula and the weight identity then give the same expression with a scalar independent of the spectral variable.

`blockSwapGramWeylIntegrand_shift` assumes such a pointwise identification with a scalar family $f(k,z)$, interchange on the initial line and a Gram shift for the compact average with continuation $M$. The initial line must be to the right of the shift threshold. The source and target profiles are smooth and compactly supported. The inner Fourier integral is integrable over the compact group, and the iterated integral equals
$$
c_J\left(\int_{\mathbb R}\overline{(WM)(2\pi i x)}\,dx+\overline{W(1)R}\right),
$$
where $W$ is the contour weight in the transported real direction and $R$ is `rightHalfPlanePoleNumerator M 1`. The proof obtains quadratic decay of the weight, applies the interchange hypothesis and uses `HasBlockSwapGramShift` on the resulting integral.

For a family constant in the spectral variable, `hasGramLineInterchange_const` needs only integrability in the compact variable for a finite measure. The product separates, and the weight is integrable by quadratic decay. `hasBlockSwapGramShift_const` gives the shift for a constant with pole condition `False` and threshold one, by analytic regularity and constant quotient growth. These lemmas leave the verification of integrability of the identity pairing to the application.
