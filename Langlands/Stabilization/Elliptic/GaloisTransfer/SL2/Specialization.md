# Regular stabilization of SL₂ for general elliptic triples

`Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.SpecializationStatement` compares
the matching predicate and both sides of the [general regular elliptic
identity](../RegularStabilization.md) with the [two character
sums](../../SL2/LabesseLanglands.md). Its only global duality hypothesis is
[`GlobalTorusTateNakayamaStatement`](../../AdelicTorusDuality.md).

## Setup

Over a number field \(F\) take \(G=\mathrm{SL}_2\) with its identity
inner twisting. [`SL2.setting`](../../SL2/Specialization.md) takes a choice of maximal torus and derived
cover, quasi-splitness of \(G\) and simple connectedness of the
derived group. Fix presentations of the quadratic extensions,
a trace index and an equivalence of nonsplit traces with strong
classes inducing that index on geometric classes. Use any matrix dual
model, any section \(R\) of equivalence classes of [general elliptic triples](../../GaloisTriple.md), any [transfer index](Transfer.md)
\(B\) for the section, and any family \(T\) of endoscopic tests.

The section chooses representatives up to equivalence. The subgroup of the
ambient L-group attached to a representative only needs individual lifts of
Galois elements. The transfer index supplies the identity
and toral classes and their multiplicities. The coefficient in the general
sum uses the [Galois action on the dual centre](../../GaloisCoefficient.md).
Under `GaloisTransfer.SL2.TransferStatement` one can choose the index so
that the toral coefficient agrees with the explicit split matrix
calculation even when the chosen representative is given by a general triple.

Let \(m\) be general orbital data, \(V\) a family of torus volumes and
\(N\) orbital data in trace coordinates with the same ambient measure
as \(m\) and with `N.Transported V`. Take a continuous compactly
supported \(f\) on \(G(\mathbb A_F)\). For a trace \(t\) write \(v_t\)
for `traceVolume I V t`, \(O_{t,a}\) for `N.value f t a` and
\(S_t=\sum_a O_{t,a}\) for `N.stable f t`. Here \(a\) runs through
the adelic conjugacy classes at \(t\).

## Matching

At the identity triple let \(S^0_t\) be `B.neutralValue T t`, the
normalized stable orbital integral of its transferred test. At the
triple corresponding to \(E/F\), write \(h_E\) for the test function
pulled back to the norm-one torus by the isomorphism in \(B\), and
\(b_E\) for the covolume of the endoscopic group in that test.
Thus \(h_E(z)\) denotes `torusValue (B.torusTests T) E z`, evaluation
at a diagonal rational point. The statement gives its normalized
stable orbital integral as \(b_E h_E(z)/2\) for every regular \(z\),
even before assuming matching. The orbit is a singleton and its
centralizer is the whole torus. The centralizer scale cancels in the
volume times the quotient integral, leaving the ambient covolume.
The relative Tamagawa invariant of the torus gives the divisor two.

The statement identifies `R.Matches` with `B.TraceMatching`. The
identity and torus equations are
\[
 S^0_t=\frac{v_t}{2}S_t,\qquad
 b_E h_E(z)=v_t\sum_a \epsilon_z(a) O_{t,a},
 \quad t=I.tr(E,z)
 \quad\text{in the torus equation}.
\]
The second equation is required for every regular \(z\) and every
determinant labelling at \(z\). The sign \(\epsilon_z(a)\) is the
quadratic Artin sign of the adelic determinant class, with \(a\)
transported to the geometric fibre of \(z\). These are Kottwitz
(9.3.1) for the two elements of the Kottwitz group. The
[obstruction comparison](../../SL2/Matching.md) explains the sign, and the
[normalization comparison](../../SL2/Normalization.md) accounts for \(v_t/2\).
The factors \(v_t\) and \(b_E\) may come from independent measures.

## The two sides

The general regular elliptic term equals `N.elliptic f V` without a
matching assumption. For a matching family the statement identifies
the stable terms separately and gives
\[
\begin{aligned}
 m.\mathrm{regularTerm}(f)
 &=\sum_i \iota(G,H_i)\,ST_i\\
 &=\frac12\sum_t v_t S_t+
   \sum_{E/F\ \mathrm{quadratic}}\frac14\,b_E
       \sum_{z\in T_E(F)_{\mathrm{reg}}}h_E(z).
\end{aligned}
\]
Here the first sum uses `R.coefficient` and `R.stableTerm`. The stable
term for the identity is the first term of the second line. The
stable term for \(E\) is \(b_E\sum_z h_E(z)\). Regularity is tested
in \(\mathrm{SL}_2\). The torus sum omits just \(z=\pm1\), whose
images are central in \(\mathrm{SL}_2\). Indeed, `RegularPoints`
requires the coefficient of \(\sqrt d\) to be nonzero, and a scalar
of norm one has square one. All other points contribute in pairs
\(z,z^{-1}\), even though every point is central in the torus.
The coefficient \(1/4\) combines the character average and the two
inverse representatives, as in Labesse–Langlands (5.9). The Lean
formula uses finite sums over the section and `tsum` in trace and
torus coordinates.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §5, pp. 755–757, (5.7)–(5.9) and the prime on the torus sum.
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §§9.2–9.7, pp. 392–396, (9.3.1), the coefficient of §9.4,
  (9.6.1), (9.6.4)–(9.6.6) and Lemma 9.7.
