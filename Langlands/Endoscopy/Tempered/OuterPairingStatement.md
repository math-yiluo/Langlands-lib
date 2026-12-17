# The outer pairing on a generic even orthogonal member

The setting is the residual even orthogonal factor of a tempered Levi. The full packet and the choice of a splitting-preserving involution follow AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, p. 17, §1.6 pp. 22–23 and §2.1 p. 34. A connected element in Remark D.2.2 (p. 182) can still involve an outer residual action if the GL part contributes the compensating determinant. Triviality of the connected generic label on the determinant kernel alone gives no value at such a residual element.

`packetRep` uses the representative of the full isomorphism class at a packet occurrence. `DetectsOuterGeneric` asks for a finite complex linear combination of matched pairs of tests. The input tests have the support specified by ECR2. The matched endoscopic values sum with these coefficients to one, and the same combination of full traces at each packet member gives zero if there is no Whittaker functional and gives the scalar action of the chosen involution on all its Whittaker functionals otherwise. This is a separate input concerning test functions and their transfer. It includes no equation for the component label. No assertion about the existence of such tests is made here. In the intended application each nonzero Whittaker space on the full side has dimension one. The case of two different eigenvalues in a single such space in Remark 2.1.2 is outside this application.

`OuterPairingStatement` assumes an even orthogonal tempered parameter with the paired packet condition, zero Arthur element, a representative $s$ outside the determinant kernel, an outer involution $\epsilon$, ECR2, detection as above and precisely two distinct occurrences with nonzero Whittaker spaces. It concludes, on the full representations $\pi_j$, that

$$
  \ell\circ\big(\langle s,\pi_j\rangle\pi_j(\epsilon)\big)=\ell
$$

for every Whittaker functional $\ell$. Both choices of extension of an invariant generic connected member are thus covered when these are the two occurrences.

The reduction is internal. At each contributing occurrence the detected trace is a sign because the involution squares to one. ECR2 with index two gives the average of the two products of trace and pairing. Since both products are signs and their average is one, each is one. Changing the extension by determinant negates its action at $\epsilon$, so on the same nonzero line the formula also forces the opposite pairing. The factor of one half in this calculation belongs to the full group on the spectral side. The endoscopic component indices are already in `ECR.Endoscopic.value`.
