# Transporting Fourier coefficients between full lattices

`spectralChange` proves [SpectralChangeStatement](SpectralChange.md).
It changes the lattice coordinates of the Fourier integrals used by
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.7–8, pp. 951–952. The origin stays fixed.

## The dual map

Let \(e : \Lambda \simeq \Gamma\) be an additive isomorphism. Choose
an ambient real basis \((b_j)\) that generates \(\Lambda\) over the
integers. `extend_lattice` defines a real linear map \(L\) by sending
\(b_j\) to \(e(b_j)\). Writing a lattice point as an integral combination
of the \(b_j\) proves that \(L\) agrees with \(e\) on all of \(\Lambda\).

`pull_phase` sends a linear form \(f\) to \(f\circ L\). This is continuous
for pointwise convergence, since evaluation at \(x\) becomes evaluation
at \(Lx\). Forms with values in \(2\pi\mathbb Z\) on \(\Gamma\) pull back
to forms with the same property on \(\Lambda\). Thus precomposition
descends to a continuous additive map \(d:T_\Gamma\to T_\Lambda\) of
imaginary tori. Evaluation on a lift gives
\[
  \operatorname{phase}_x(d t)=\operatorname{phase}_{e x}(t).
\]
The basis phases are the circle coordinates of the homeomorphism
`Schwartz.TorusCoordinates.torusHomeo` in
[FourierSeriesProof](Schwartz/FourierSeriesProof.md). They separate
points, so the displayed identity determines \(d\) uniquely. Applying it
twice shows that the map constructed from \(e^{-1}\) inverts \(d\) on
both sides.

## Probability measure and the negative phase

Let \(\tau\) and \(\sigma\) be Haar probabilities on \(T_\Gamma\) and
\(T_\Lambda\), as in VIII.1.2, p. 936. The pushforward of \(\tau\) by the
continuous surjective homomorphism \(d\) is Haar and has mass one.
Uniqueness in `spectralMeasure` identifies it with \(\sigma\).
The continuous injection from the compact torus to the Hausdorff torus
is a closed embedding, hence a measurable embedding. The integral
change of variables therefore applies to the total Bochner integral.
Using the phase identity at \(-x\) and commuting the two factors gives
\[
  \int J(d t)\operatorname{phase}_{-e x}(t)\,d\tau(t)
  =\int \operatorname{phase}_{-x}(s)J(s)\,d\sigma(s).
\]
These are `Schwartz.torusCoefficient` and `WeightedPadic.heightCoefficient`.
The equality holds for every \(J\), with both total integrals zero in the
nonintegrable case.
