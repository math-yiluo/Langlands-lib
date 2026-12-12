# Haar measure of Cartan tubes

Write \(K_0\) for the maximal compact subgroup viewed in \({}^{0}G\).
Given Iwasawa coordinates \(d\), a finite family \((\alpha_i)\) of linear
forms on the split subspace and a Borel Haar measure \(\mu\) on \({}^{0}G\),
`CartanTubeVolumeStatement` is the following estimate. For every fixed
compact set \(D\subset{}^{0}G\), there is a finite constant \(C\)
such that

\[
  \mu(K_0aD)\le C\exp(2\rho(H))
\]

whenever \(\alpha_i(H)\ge 0\) for every \(i\) and
\(a=\exp H\) belongs to \({}^{0}G\). The inequality is in the extended
nonnegative reals.

The theorem `cartanTubeVolume` proves this property for a Borel Haar
measure when the nilpotent space has a simultaneous basis with
eigenvalues \(\alpha_i(H)\) under \(\operatorname{ad}H\) and
\(2\rho(H)=\sum_i\alpha_i(H)\). It uses the compact basis from
`IwasawaCoordinates.compactRootBasis` and transports the positive local
Haar density of the ordered product exponential chart to \(K_0\).
In the chart it scales the \(i\)-th restricted root coordinate by
\(e^{-\alpha_i(H)}\) and keeps the centralizing coordinates fixed.
Conjugation by \(a^{-1}\) multiplies the positive and negative root
components by \(e^{-\alpha_i(H)}\) and \(e^{\alpha_i(H)}\), respectively.
Both coefficients remain in fixed compact intervals on the scaled box.
The images of the conjugated boxes under inversion therefore lie in a
fixed compact subset of \({}^{0}G\), obtained from products of exponentials
and the closed embedding into the unit group.

The packing inequality `compactChartPacking` bounds the tube measure
times a positive constant times the product of the scales. That product
is \(e^{-2\rho(H)}\). The remaining measure factor is finite by compactness
and is independent of \(H\).
