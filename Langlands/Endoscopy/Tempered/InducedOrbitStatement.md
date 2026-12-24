# The distinguished orbit on the induced side

`InducedOrbitStatement` gives the source orbit conditions for the regular coefficient comparison in AGIKMS, Appendix D.4, pp. 188–189. It isolates the part of that argument which can be carried out before choosing a transfer to an endoscopic group.

Fix a Haar measure \(\mu\), an additive character \(\psi\) and a finite family \(\rho\) on the Levi group. Assume the cell conditions `InducedWhittaker.Cells` for the parabolic and the two Whittaker data, smoothness after pullback to the parabolic and dimension one for each nonzero Levi Whittaker space. Take the normalized inductions indexed by the Weyl-fixed classes and a splitting \(D\) of each one. The source family `occurrenceFamily D` keeps every summand with its occurrence index.

For a germ expansion \(A\) of this family with continuous group action, suppose `OrbitFiber` gives a decomposition of the fiber of \(f\) over \(f(0)\) into regular and lower orbits with their quotient measures. Fix a regular index \(a\) with `WhittakerLattices` for the same character, chart, measure and Fourier data. Then \(A\) has `Orbital` and all regular orbital distributions are invariant. It also has `AtOrbit` at \(a\). In particular \(A.x(a)\) avoids the supports of the other terms, and every occurrence has at most one Whittaker functional up to scalars.
