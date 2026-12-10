# Central covariance of character pairings

If a central subgroup acts on a discrete series by \(\kappa^{-1}\),
then `RealReductiveGroup.normalizedInverseCoefficient_mul` shows that
the normalized inverse coefficient transforms by \(\kappa\) under
left translation. This follows by applying the scalar action to
the inverse of the translating element inside the coefficient.

For a regular character function \(\Theta\) and an element \(z\)
of `⁰G` acting by a scalar \(s\), `ae_regularCharacter_mul` proves
\(\Theta(zg)=s\Theta(g)\) almost everywhere. Extend smooth compact
tests on `⁰G` to split-character tests on \(G\). A compact cutoff
equal to one on a given compact set gives local integrability.
Left translation of a test by \(z^{-1}\) multiplies the integrated
operator by \(s\), by left Haar invariance and the representation
law. Taking traces gives equality against all smooth compact tests,
so uniqueness of the locally integrable density gives the claimed
almost-everywhere formula.

For a function transforming by \(\kappa\), left Haar invariance
makes the integral against \(\Theta\) equal to its product with
\(\kappa(z)s\). An irreducible tempered representation with the
specified split action is admissible and has a scalar central
character. A mismatch on the central subgroup therefore provides
a \(z\) for which \(\kappa(z)s\ne 1\). This proves
`integral_mul_temperedCharacter_eq_zero_of_central_mismatch`.

The trace characterization of a regular character function follows
Knapp, *Representation Theory of Semisimple Groups* (1986), §X.1,
p. 333, and Theorem 10.36, p. 372. The scalar central action uses
`irreducibleAdmissibleCharacters`, corresponding to Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed. (2000), §§0.2.4–0.2.7, pp. 3–4.
