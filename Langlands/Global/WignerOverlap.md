# Joint Wigner decay from the two test families

`reflectedOverlap` is the convolution of $|f|$ with itself, the majorant
in `norm_phaseWigner_le`. Suppose the tests satisfy `HasTestDecay`. If
$K$ is their common compact support bound in the finite coordinates,
then a positive reflected overlap requires the sum of two elements of $K$
in those coordinates. Otherwise the integrand vanishes everywhere.

For measures with `HasSplitMajorants`, `HasTestDecay.weighted_majorant`
produces one integrable majorant for the magnitudes after multiplication by
$(1+\|x_1\|)^k$. Indeed the weighted magnitudes still decay rapidly so
`exists_schwartz_majorant_of_decay` applies on the real coordinates. For the
convolution at $z$ use

$$1+\|z_1\|\le (1+\|x_1\|)(1+\|z_1-x_1\|).$$

Use the integrable estimate on the first factor of the weighted product and
a uniform constant for the second. This proves `HasTestDecay.reflectedOverlap_bound`.

`HasTestDecay.wigner` assumes the tests and their Fourier transforms are
measurable, integrable, and satisfy `HasTestDecay`, with Fourier inversion
on the tests. Under the symmetric pairing and invariant measure hypotheses
of `norm_phaseWigner_le_fourier` and `HasSplitMajorants`, that estimate and
`norm_phaseWigner_le` bound the Wigner magnitude at $(x,y)$ by the reflected
overlaps of the test at $x$ and its transform at $-y$, respectively.
The two support bounds give a common compact product. Using the estimate
for whichever real coordinate has larger norm gives joint rapid decay.
