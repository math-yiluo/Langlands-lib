# Unramified twists of the Steinberg rotation-coset trace

Let \(F\) be a \(p\)-adic field with uniformizer \(\varpi\), \(N>0\),
and \(K=\mathrm{GL}_N(\mathcal O_F)\). For a block shape \(B\) of \(N\),
write \(I_B\) for its standard parahoric and \(\zeta\) for the Iwahori
rotation. The test is \([K:I_B]1_{\zeta^k I_B}\), with ambient Haar
measure normalized by \(\mu(K)=1\).

`SteinbergRotationCosetTwistStatement` provides a Steinberg witness with
the elliptic character value \((-1)^{N-1}\). If \(\chi:F^\times\to
\mathbb C^\times\) is trivial on \(\mathcal O_F^\times\), its determinant
twist is admissible and has trace

\[
\operatorname{tr}\bigl((\chi\circ\det)\mathrm{St}_N\bigr)
       \bigl([K:I_B]1_{\zeta^k I_B}\bigr)
=
\begin{cases}
\chi(\varpi)^k(-1)^{(N-1)k}, & B=(1)^N,\\
0, & \text{otherwise}.
\end{cases}
\]

## Proof

`normalizedRotationTest_eq_rotationCosetTest` identifies the two
tests on the same coset. The open parahoric \(I_B\) lies in the compact
group \(K\) and has finite index there. The Haar volume formula gives
\(\mu(I_B)=[K:I_B]^{-1}\), so the coefficient of the mass-one test is
the index.

`distribution_twist_rotationCosetTest` applies to any admissible
representation with an admissible determinant twist. The determinant
character has open kernel since it is trivial on \(K\). For \(x\) in
the coset, write \(x=\zeta^k j\) with \(j\in I_B\). The determinant of
\(j\) is a unit and \(\det\zeta=(-1)^{N-1}\varpi\), so the test
weighted by the determinant character is
\(\chi(\varpi)^k[K:I_B]1_{\zeta^k I_B}\). The character distribution
identity for weighted tests and linearity give the same scalar factor
in the trace.

`steinbergRotationCosetTwist` takes the Steinberg witness and mass-one
trace formula from `steinbergParahoricRotationTrace`. The open-kernel
twist preserves admissibility. Substituting the mass-one trace into the
twisted trace identity gives the formula above.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires et le lemme fondamental*, Lemma V 9 (printed p. 874) and its
application to unramified determinant twists in the proof of Lemma
V 11, formula (1) (printed p. 877).
