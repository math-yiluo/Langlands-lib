# A test function criterion for covered elliptic orthogonality

`KPEllipticTestFunctionStatement` is a sufficient analytic condition for the
pairing in Flicker–Kazhdan §24, derived by separating the two evaluations of
an integral in the coefficient approach to elliptic orthogonality. Compare
`BaseChange.ellipticOrbitalCoefficient` and `BaseChange.ellipticCoefficientTrace`
for the corresponding linear group calculations. The criterion requires no
specific form of the function and is stated here without proof.

Take the field, cover, faithful kernel character, central quotient Haar
measure, representations and character values of
`KPEllipticOrthogonalityStatement`. Let $W$ be the determinant window with
degrees in $[0,rn)$. Write $\chi$ for the first character extended by zero
off the regular elliptic locus. The criterion asks for a Haar measure $\mu$
on the cover and a measurable anti-genuine function $f$ such that

* $\chi 1_W f$ is integrable for $\mu$ and its integral is one for equivalent
  representations and zero otherwise.
* At every good regular elliptic lift $g$, the average of $f(xgx^{-1})$
  over the central quotient gives $\overline{\Theta_\pi(g)}$. The averaging
  measure is the pushforward of $\mu|_W$. The original central quotient
  measure serves to specify square integrability of the representations.

`kpEllipticOrthogonality_of_testFunction` proves the implication assuming also
`KPCharacterLocalIntegrabilityStatement`. Local character bounds yield
integrability of the explicit quotient products by
`kpEllipticTorusClauses_of_characterLocalIntegrability`. Choose auxiliary Haar
measures on the closed torus preimages and apply `kpEllipticWindowWeyl` with
`kpWeylIntegrationFormula`. The orbital condition identifies each weighted
average with the corresponding quotient product by
`ellipticTorusCharacterProduct_eq_kpEllipticTorusAverage`. The integral
condition then evaluates the required sum for the original arbitrary torus
quotient measures.
