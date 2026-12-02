# The VII.2 pairing for both VIII.2.3 convolution tests

For an intrinsically cuspidal Schwartz function `f`, a point `g`, and a
smooth section `v` on an actual proper semistandard orbit, the convolution
tests are `h ↦ conj (f (g * h⁻¹))` and `h ↦ conj (f (h⁻¹ * g))`. Lean
builds both using the existing Schwartz inversion, translation, and
pointwise complex conjugation operations.

`ProperPacketConvolutionIntegrabilityStatement` requires product
integrability of the conjugate test times the actual density and orbit
coefficient on the product of ambient Haar and the source-normalized
orbit measure. `ProperPacketConvolutionPairingStatement` uses these inputs
to express each convolution at `g` by `GlobalForm.componentForm`, with the
actual Fourier component of its test in the conjugate-linear argument.
The Fourier component uses the conditional VII.1.3 smooth lift. Its
construction needs no finite-support premise.

The ambient Haar measure is the same measure in the convolution, Fourier
transform and pairing. The separate quotient Haar choices for the inducing
representations enter their formal degrees and the normalized orbit measure.
The local field and the complex smooth representation carriers have
independent universes. The rational-point construction applies to connected
reductive groups over nonarchimedean local fields of arbitrary characteristic.

The convolution-to-pairing identities in `CuspidalConvolution` and the
pointwise evaluations of the two test functions express each convolution as
a pairing with the test in the first argument. At a representative of an
orbit point, VII.1.1(ii) identifies the pairing of the coefficient with the
test through the actual Fourier tensor and the inverse-degree product form.
Hermitian symmetry gives the conjugate-first order. The packet and component
form both use the same density and normalized orbit measure. A Fubini identity
for an integral of coefficient functions exchanges the group and orbit
integrations and factors the density out of the inner group integral.

J.-L. Waldspurger, *La formule de Plancherel pour les groupes
p-adiques (d’après Harish-Chandra)*, Journal of the Institute of Mathematics
of Jussieu 2 (2003), printed pp. 319 and 322, VII.2 formula (1) and the proof
of VIII.2.3. [DOI](https://doi.org/10.1017/S1474748003000082)
