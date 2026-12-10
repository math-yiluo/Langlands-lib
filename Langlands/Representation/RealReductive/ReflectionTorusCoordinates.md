# Logarithmic coordinates for the torus of a root reflection

`complexTorusExp` is the coordinatewise exponential from the additive complex
Lie algebra of a split torus to its multiplicative group of complex points. Each
nonzero coordinate has a logarithm. Its kernel is the image of the map sending
an integer vector \(a\) to \(2\pi i a\), and the half-period of \(a\) exponentiates
to the cocharacter with coordinates \(a\) evaluated at \(-1\).

`RealReductiveGroup.hasReflectionLatticeObstruction_of_torusCoordinates` uses
coordinates for the centralizer of the Cartan in a complex subgroup containing
the entire real group being tested. In a cocharacter basis the involution on
the lattice is an integer matrix \(S\), and its action on the complex Lie algebra
is \(z \mapsto S\overline z\). The period map intertwines this action with
\(-S\), and exponentiation intertwines it with the conjugated monomials on torus
points. The specified coroot cocycle is therefore the exponential of its
half-period, as required by `HasReflectionLatticeObstruction`.

This is the logarithmic computation underlying the use of the cocharacter
quotient in Shelstad, *Orbital integrals, endoscopic groups and
L-indistinguishability for real groups* (1983), §2.10, printed p. 2.23, and
(3.7.5), printed p. 3.20. The cocharacter coordinates, the reflection
representative with its cocycle in the convention \(n^{-1}\bar n\), and the
nonzero lattice class are hypotheses of the constructor. The coordinatewise
facts use Mathlib's complex exponential and logarithm.

Source `shelstad-1983-orbital-integrals-realgroups` has SHA-256
`4ef2add05bf7e73cc0c46f44cf9117c486a9019a677cb89e7ce981dc15974700`.
