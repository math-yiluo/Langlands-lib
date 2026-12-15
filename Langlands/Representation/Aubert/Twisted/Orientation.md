# The orientation factor of twisted Aubert duality

## Determinant coordinates

Write \(S\) for the finite linearly ordered type `ι` of simple roots. In
`Langlands.Aubert.Twisted`, the index \(s=S\setminus J\) records the removed
roots, as in `General.StandardComplex.removedFamily`. Thus the source degree
\(|J|\) corresponds to degree \(|s|\) of the connected cochain complex.
`OrientationLine s` uses the coordinate in \(\mathbf C\) with unit vector
\[
 E_s=e_{i_1}\wedge\cdots\wedge e_{i_k},\qquad i_1>\cdots>i_k,\quad k=|s|,
\]
in the top exterior power of \(\mathbf C^s\). The empty wedge is 1.
This is a coordinate model. Lean uses the scalar directly and does not
require an exterior algebra implementation.

For a permutation \(a\) of \(S\), `orientationMap a s` sends this vector to
the wedge of the \(e_{a(i_j)}\) in the displayed order. To express it in
\(E_{as}\), count pairs \(i<j\) in \(s\) with \(a(j)<a(i)\). Each pair
reverses order, giving the multiplier `orientationSign` equal to
\((-1)^{\texttt{inversionCount}\ a\ s}\). This works also when \(as\ne s\).

## A single arrow

Take \(i\in s\), \(I=S\setminus s\) and \(J=I\cup\{i\}\). The source
insertion \(\epsilon_I^J\) appends \(e_i\) **on the right**. It must cross
exactly the smaller roots in the decreasing wedge \(E_{s\setminus\{i\}}\).
Consequently `orientationInsert s i hi` multiplies by `CutComplex.sign s i`.
This accounts for the choice of decreasing order. Switching from increasing
to decreasing changes both bases in the permutation map by the same
\((-1)^{k(k-1)/2}\), leaving its scalar unchanged.

`OrientationTransportStatement` states transport of complements, transport
of erasure and the equality
\[
  \lambda_s(a)\epsilon_i=\epsilon_{a(i)}\lambda_{s\setminus\{i\}}(a)
\]
in removed-root notation, both on the multipliers and on every input scalar.
It also states the square law when \(a^2=1\). In the connected diagram,
identifying \(f\otimes z E_s\) with \(z f\) gives exactly the sign in
`CutComplex.Diagram.step` multiplying the quotient transition in
`General.Complex.differential`. Under the twist, the transported function
acquires the additional factor `orientationSign a s`. No chain map is
assumed or asserted here.

`TwoRootOrientationStatement` uses `Equiv.swap (0 : Fin 2) 1` and
`Finset.univ \ (∅ : Finset (Fin 2))`. The only reversed pair is \((0,1)\),
so the predicted map is \(z\mapsto -z\). Both propositions are targets,
with no proofs in this module.

## Sources

* `agikms-2410-13504-v3`, Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
  `Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
  folder SHA-256 `f6f6af43b252725eb21cf10016a5b2017d52f439438f66f0df99aebc883c2042`,
  PDF SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  Appendix B.1 p. 157 (line, right insertion and tensor factor), B.4 pp. 161–162
  (involution and induced permutation).
* `cheng-kaletha-2607-10660-v1`, Cheng and Kaletha,
  `Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
  folder SHA-256 `9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`,
  PDF SHA-256 `4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`,
  §2.7 pp. 14–15, construction after (2.7.1) and Lemma 2.7.1(2).
  The combinatorial part needs only the permutation induced there.
