# The test multiplier in a representation

For the test multiplier attached to a Casimir form with adapted basis,
`integrated_casimirMultiplierTestAction` proves the integrated-operator
identity on any Harish-Chandra vector \(x\) satisfying \(d\pi(\Omega)x=zx\).
It uses the measure `measureFromTop` on the group obtained by pushing the
measure on the full subgroup forward under inclusion. The wave construction
uses a regular Haar measure invariant under right translation and inversion.
The corollary `integrated_casimirMultiplierTestAction_of_character` takes
\(z=\chi(\Omega)\) when the centre acts through \(\chi\).

The proof pairs with an arbitrary continuous linear functional. The original
test lies in a compact Cartan tube and the wave construction enlarges its
radius by at most the profile radius. `CasimirCoefficientCutoff` realizes
the conjugate matrix coefficient by a test on a neighbourhood of a tube
containing both supports, with local eigenvalue \(\bar z\). The pairing
formula of `CasimirMultiplierTestPairing` now gives the factor
\(\alpha.\mathrm{transform}(z)\) in the coefficient integral. This scalar
argument works for Fréchet representations. For Hilbert representations,
continuous functionals commute with the given Bochner integrals and separate
vectors, which proves the operator identity.
