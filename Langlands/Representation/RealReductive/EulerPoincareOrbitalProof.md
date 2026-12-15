# Orbital integrals of Euler–Poincaré functions

In `Langlands.RealReductive`, `eulerPoincareOrbital` applies
`eulerPoincareOrbitalReduction` with the Borel structure on `⊤ : Subgroup G`.
The construction `eulerPoincareFunctionReduction` takes `kFiniteMultiplier`
and `eulerPoincarePrinciple` as inputs. The orbital calculation also uses
`regularizedMeasureOrbital`, `nonEllipticFixedVector` and
`compactSubgroupConjugate`.

If there are no elliptic regular elements, the fixed vector forces the
Euler–Poincaré density to vanish and one can take the zero function.
Otherwise the reduction uses the density on the maximal compact subgroup.
After conjugation into that subgroup, the determinant in the regularized
measure formula cancels the determinant in the density at an elliptic regular
element. This gives the character value after multiplication by the centralizer
mass. The density argument follows Clozel–Labesse, *Orbital integrals and
distributions* (2011), Lemma 3.2, p. 111, and Proposition 3.3, p. 112.
