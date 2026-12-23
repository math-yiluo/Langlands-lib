# Ambient height and the two real perturbation sums

`OrbitalHeightStatement` supplies the scalar cutoff laws underlying
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.3, p. 474, for the orbital formulas in II.1.2 and II.1.5. It uses the
data of `RealJData` and the actual real height coordinates of `realHeight`.

For any finite family of twist-invariant rational characters \(\chi_i\)
and any coordinate origin \(v\), set
\[
H(x)_i=v_i+\log|\chi_i(x)|.
\]
The assertion includes continuity of \(H\) and invariance under twisted
conjugation. Write \(\iota(p)=j(p)z\) for `LeviChart.point` and let \(b\)
be a continuous complex function of the height.

* The unweighted Levi orbital integral at \(p\), with character restricted
  along \(j\), takes multiplication of its test by \(b\circ H\circ\iota\)
  to multiplication of its value by \(b(H(\iota(p)))\). This is stated
  for the neutral denominator and any measure on the left quotient.
* For compact smooth ambient tests \(f,g\) with \(g=(b\circ H)f\), the
  equisingular integral has the same multiplier when defined with the
  initial height family and Euclidean volume.
* At logarithmic perturbation \(u\) the multiplier of the entire sum is
  \(b(H(\iota(\exp(u)p)))\), for any chamber correction family. In particular
  one scalar applies to every Levi term at that perturbation.
* For each of `arthurJ` and `weightedJ`, if the corresponding sum for \(f\)
  converges to the specified value along the regular approach, the value for
  \(g\) is the value for \(f\) times \(b(H(\iota(p)))\).

The integral equalities use the Bochner integral convention of the defining
formulas. They do not assert absolute integrability or convergence of the
unmultiplied sums. Smooth compactly supported height cutoffs and smooth
height maps give the test relation used here through `multiplyByCutoff`.
