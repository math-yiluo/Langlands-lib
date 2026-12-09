# DiscreteSeriesCoefficientCharacterPairingStatement

`Langlands.RealReductive.DiscreteSeriesCoefficientCharacterPairingStatement`
concerns a linear real reductive group of inner type and a Haar measure
\(\mu\) on \(^{0}G=\ker H_G\). Let \(\pi\) be an irreducible discrete
series modulo \(A_G\), with split character \(\chi^{-1}\) and central
character \(\omega\). For a unit \(K\)-finite vector \(x\) and its
formal-degree normalization \(d\) with respect to \(\mu\), put
\[
 b(g)=d\langle x,\pi(g^{-1})x\rangle,\qquad g\in{}^{0}G.
\]
The normalization and the coefficient are
`R.IsNormalizedInverseCoefficient π μ x d` and
`R.normalizedInverseCoefficient π x d`.

Let \(\tau\) be irreducible and tempered with the same split character.
For every \(\Theta_\tau\) satisfying `IsRegularCharacterFunction τ χ μ`,
the function \(b\Theta_\tau\) is \(\mu\)-integrable. If \(\tau\) lies
outside the discrete series modulo \(A_G\), its integral is zero.
This is S13.2 of the real reductive groups design note.

The source for the integrability assertion is the Weyl integration
argument with the absolute orbital bound in Harish-Chandra (1966),
Theorem 5, p. 32, and the discriminant-weighted character bound in
Theorem 7, pp. 38–39. Combining the bounds with the rapid decay of the
coefficient gives absolute convergence. The character pairing on the
coefficient then agrees with the trace pairing by Schwartz approximation.
Wallach, *Real Reductive Groups I* (1988), Theorem 7.4.10, pp. 249–250,
and Corollary 8.6.3, p. 322, give the corresponding orbital and character
estimates in the real reductive setting.
[Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966)](https://projecteuclid.org/journals/acta-mathematica/volume-116/issue-none/Discrete-series-for-semisimple-Lie-groups-II--Explicit-determination/10.1007/BF02392813.pdf).

For vanishing, the matrix coefficients of \(\tau\) obey the spherical
majorant of Harish-Chandra's Theorem 10, pp. 52–53. Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 8.53,
p. 260, relates this majorant to the \(L^{2+\varepsilon}\) definition
of temperedness. Integration against inverse coefficients gives an
intertwiner on the \(K\)-finite modules. A nonzero intertwiner would
identify the two irreducible modules and yield unitary equivalence on
\(^{0}G\), by Wallach, Theorem 3.4.11, pp. 85–86.
