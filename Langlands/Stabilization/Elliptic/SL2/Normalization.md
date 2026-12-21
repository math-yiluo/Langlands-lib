# Comparing the two orbital normalizations for SL₂

`Langlands.Stabilization.Elliptic.SL2.NormalizationStatement` relates
the [general orbital integrals](../RegularOrbitalData.md) for the
identity inner twisting of \(G=\mathrm{SL}_2\) to the
[orbital integrals indexed by traces](Orbital.md).

Let \(F\) be a number field. Fix presentations of its quadratic
extensions, a trace index \(I\) and any equivalence \(e\) from nonsplit
traces to strongly regular elliptic classes identifying the geometric
class of \(e(t)\) with \(I(t)\), as in [StrongIndex](StrongIndex.md).
For the identity twisting the image of \(e(t)\) is \(I(t)\).
The invariant \(\tau_1\) computed on the centralizer torus of the
chosen strong representative of \(e(t)\) equals \(2\).

Take general orbital data \(m\) for this twisting. Take measures \(V_E\)
on the quadratic norm-one tori and orbital data \(M\) for \(I\) with
ambient measure \(m.dg\). Require `M.Transported V` as in
[Measures](Measures.md). Write \(v_t\) for `traceVolume I V t`, the
covolume of the torus of the quadratic field determined by \(t\).
There is no equality hypothesis on the centralizer measures for \(m\)
and \(M\), or on their choices of representatives.

For every continuous compactly supported complex function \(f\) on
\(G(\mathbb A_F)\) the statement gives
\[
  m.\mathrm{regularTerm}(f)=M.\mathrm{elliptic}(f,V),\qquad
  m.\mathrm{stableOrbital}(f,e(t))=
    \frac{v_t}{2} M.\mathrm{stable}(f,t).
\]
More precisely, for every adelic class \(a\) over the image of \(e(t)\)
and its relabelling \(a'\) over \(I(t)\), it gives
\[
  m.\mathrm{normalized}(f,e(t),a)=
    \frac{v_t}{2} M.\mathrm{value}(f,t,a').
\]
The factor \(v_t\) retains the centralizer volume in Labesse–Langlands
(5.7) and Kottwitz (9.6.1). Dividing that product by \(\tau_1\) gives
the normalization of the orbital integrals in the character sums.
In particular when \(v_t=2\) the normalized value is the ordinary
orbital integral in the trace coordinates. These comparisons require
no Tamagawa volume hypothesis.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §5, pp. 755–756, (5.7) and the character average following (5.8).
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §§9.1–9.6, pp. 391–395, especially (9.3.1), (9.6.1) and (9.6.5).
