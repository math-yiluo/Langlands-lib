# Uniform polar hyperplanes after endoscopic assembly

`RealEndoscopicPolesStatement` isolates the last finite-pole assertion in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.6.6, pp. 1095–1096, used in IX.7.4, pp. 1108–1109. Fix an elliptic
reading on one component of the Levi and consider the compact rational
map. Use the normalizations of `RealFirst` for the first maps and
`HeightSpectrum` for the Fourier transform on the imaginary axis. In these
coordinates the parameter on that axis corresponds to $2\pi i$ times the
covector represented by the integration variable.

`HasPolarBound axis y H` means that $y$ is the height Fourier coefficient of
a Schwartz function given on the axis by a function $F$ analytic at every
point outside the finite union $\bigcup_{(u,c)\in H}\{z:u(z)+c=0\}$. This
records only the part of meromorphic continuation used for the finite-pole
argument. It gives no bound on pole orders or growth on vertical strips.

Assume bounded representatives of transfers at each prescribed set of input
types, agreement of the assembled map with the first maps after transfer,
and the expression of the fixed elliptic reading as a sum of readings on
the transfers. For each stable summand and each fixed set of types there,
assume a uniform finite family of possible poles in the allowed collection
`bad`, as in IX.6.2. Under `RealEndoscopicBoundsStatement` and the indicated
family result there is one finite family in `bad` for the assembled height
spectrum valid for all inputs on any given finite set of types. The family
may depend on the elliptic reading.
