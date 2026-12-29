# Fourier analysis and induction for compact theta

`twistedThetaSpectrum` proves
[TwistedThetaSpectrumStatement](TwistedThetaSpectrum.md) by the argument
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.8(1)–(2), p. 952. Fix a Levi level \(l\), a full lattice
\(\Lambda\), an identification \(e\) of the height group with \(\Lambda\),
and the supplied `HeightChange` \(T\). Write \(B\) for the resulting orbital
chart and \(\pi\) for the range of the common trace family at \(l\).

For a class in this chart, `HasSpectrum` asks for rapid decrease of its
height coefficients and a coroot-rational extension of their Fourier
series, for each functional in the specified family. The family here is
\(\operatorname{span}_{\mathbb C}\pi\). Application to every tempered
trace requires that all such traces lie in this span.

## The ordinary map at a strict inclusion

Suppose \(l<g\). Fix an ambient test \(f\) and a trace label \(i\).
Write \(C\) for the weighted character model at this inclusion, \(e_C\)
for its height coordinates and \(W\) for its weighted character evaluated
at the model index of \(i\) and at \(f\). The standard basis exhibits the
model lattice as full. The map \(E=e\circ e_C^{-1}\) sends its lattice
to \(\Lambda\). [Spectral change](SpectralChangeProof.md) provides the
dual map \(d\) in the opposite direction on imaginary tori. By
`CharacterTower.Rational` there is a coroot-rational function \(J\) whose
imaginary restriction \(J_0=W\circ d\) is smooth. This smoothness and the
rational extension of the weighted character are hypotheses.

Choose Haar probability \(\sigma\) on the imaginary torus of \(\Lambda\)
using `spectralMeasure`, as in VIII.1.2, p. 936. Let \(c_i\) be the height
coefficients of \(T(\phi_l^g f)\) for the trace \(i\). For each height \(y\),
`HeightChange.component` recovers the old slice at \(y\) from the new
one at \(e(y)\). `CharacterTower.Represents` identifies its trace with the
model coefficient. Since \(E(e_C(y))=e(y)\), the transport identity gives
\[
  c_i(e(y))
  =\int \operatorname{phase}_{-e_C(y)}(s) W(s)\,d\sigma_C(s)
  =\int J_0(t)\operatorname{phase}_{-e(y)}(t)\,d\sigma(t),
\]
where \(\sigma_C\) is the model Haar probability. The ambient test and
the Levi trace retain their respective Haar measures. Surjectivity of
\(e\) gives equality of the entire coefficient sequences.

The analysis clause of [fourierSeries](Schwartz/FourierSeriesProof.md)
now gives rapid decrease and \(\operatorname{series}(c_i)=J_0\), as in
VIII.1.7, p. 951. Thus \(J\) itself witnesses rationality for the supplied
coroot rays in the sense of [IsCorootRational](Schwartz/Rationality.md).
`EndoscopicSpectrum.has_iff` combines these conclusions for all common
traces, and `EndoscopicSpectrum.linear` extends them to the complex span.

## The other entries and the recursion

On the diagonal the ordinary map includes a compact class. Transport
preserves this inclusion by `HeightChange.compact`. Such a class has
only finitely many nonzero height components by `orbitalClassCoefficient`,
so `EpsilonSpectrum.compactSpectrum` gives both properties. When
\(l\nleq g\) the ordinary map is zero. This case uses the submodule \(U\)
of classes satisfying `HasSpectrum` on the span, obtained from
`EndoscopicSpectrum.linear`.

For compact theta, `CompactSystem.compactThetaStatement` gives the
recursion of VIII.1.5(1), p. 946, using the density and conjugation
laws. Lift a compact orbital class \(x\) at \(g\) to a test \(f\). Then
\[
  T({}^c\theta_l^g(x))
   = T(\phi_l^g(f)) - \sum_{k<g} T({}^c\theta_l^k({}^c\phi_k^g(f))).
\]
Here \(T\) denotes the linear map on classes. By well-founded induction
on the finite partial order, each summand lies in \(U\). The ordinary
term also lies in \(U\), so closure under finite sums and subtraction
proves the assertion at \(g\).
