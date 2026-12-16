# A CM period row retaining the integral index

For a CM model $T$, `IndexedRow` combines `PeriodIndex` with the row formula
$$
 \beta(1,c(xb))=l(x)
$$
for the normalized period form averaged with the chosen trace basis. Both conditions use the same period frame and Riemann form.

Assume `GeometricPeriodIndexStatement`. Given the reference, a diagonal isogeny to its diagonal image, and a translate with nonzero diagonal functional, `VirtualReference.exists_indexedRow` obtains this row with that functional as $l$ in even dimension $[E:\mathbf Q]n$. The change $b$ gives a rational away frame and its real norm test agrees with the parity of the CM type. The nonzero $c$ also gives the factor of the averaged polarization in the translated pullback.

The proof selects the period frame and Riemann form with the integral comparison first. It uses regular coordinates for their away pairing, computes the factor of the translated polarization, and transfers the averaged row along the isogeny. The diagonal Weil frame then supplies $b$. Nonvanishing of the functional forces $c\ne 0$. The real comparison for $cb$ gives a change with that value. Dividing by $b$ exhibits the pullback factor as a change whose real norm test holds by positivity, so removing it preserves the real test. The construction retains the original row and index throughout.
