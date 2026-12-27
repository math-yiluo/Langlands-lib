# Changing lattice coordinates in a Fourier coefficient

Mœglin–Waldspurger, vol. 2, VIII.1.2, p. 936, fixes total mass one
on the imaginary torus. VIII.1.7, p. 951, and VIII.1.8, pp. 952–953,
use the negative exponential for Fourier coefficients of traces and
weighted characters. `SpectralChangeStatement` gives the change of
coordinates needed when the weighted character model and the
Schwartz condition use different full lattices for the same height
group, with the same origin.

Let \(e:\Lambda\longrightarrow\Gamma\) be an additive isomorphism of
full lattices. Write \(T_\Lambda\) and \(T_\Gamma\) for the real duals
modulo periods. There is a unique additive map \(d:T_\Gamma\to T_\Lambda\)
with
\[
 \operatorname{phase}_x(d t)=\operatorname{phase}_{e x}(t).
\]
It is continuous and bijective, and pushes the Haar probability
measure \(\tau\) to the Haar probability measure \(\sigma\). Thus
for \(J:T_\Lambda\to\mathbb C\),
\[
 \int_{T_\Gamma} J(d t)\operatorname{phase}_{-e x}(t)\,d\tau(t)
 =
 \int_{T_\Lambda} \operatorname{phase}_{-x}(s)J(s)\,d\sigma(s).
\]
The two sides use `Schwartz.torusCoefficient` and
`WeightedPadic.heightCoefficient` respectively. The identity uses
the total Bochner integral convention, which assigns zero to
nonintegrable functions. The statement gives no integrability
assertion for arbitrary \(J\).
