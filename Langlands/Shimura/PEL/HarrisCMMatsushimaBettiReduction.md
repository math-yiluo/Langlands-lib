# Transfer of Hecke occurrence from Betti to λ-adic cohomology

The Betti tower in `HarrisCMMatsushimaBettiReduction` uses the product of the
adelic quotient cohomology over the copies in the chosen complex
uniformization. `cmHarrisComplexBettiLevelCohomology` extends these level
modules to \(\mathbb C\) using the specified embedding of the coefficient
field. The transporter pullbacks act componentwise. Level elements act as
the identity, so the presheaf defines a smooth finite adelic representation.
`cmHarrisComplexBettiTowerHeckeMultiplicity` uses the fixed vectors of this
representation and of the complexified finite representation, with their
usual double-coset actions.

`cmHarrisMiddleDegreeOccurs_of_complexBettiOccurrence` uses a division
datum with a chosen complex uniformization and an admissible finite
representation. It assumes a transporter-natural comparison of the
\(\lambda\)-adic level presheaf with the Betti presheaf after extending
scalars. At each \(\lambda\), the
comparison descends the \(\lambda\)-adic fixed-vector comparison to the
Betti tower over the number field. The complex Betti occurrence is an
input conditional on this Betti fixed-vector comparison. Admissibility makes the fixed
vectors in the source finite-dimensional. The Hecke Hom comparison then
descends nontriviality from \(\mathbb C\) to the number field and carries it
to the completion at \(\lambda\). The left tensor unitor is Hecke-linear
and identifies the completion-valued tower with its extension of scalars
to the completion itself. The conclusion is `CMHarrisMiddleDegreeOccurs`
in the exact order of its quantifiers, with the established action of the
level Hecke algebra.

For the geometric and automorphic setting, see Harris–Taylor, *The Geometry
and Cohomology of Some Simple Shimura Varieties*, III.1–2, pp. 91–92 and
103–104, and Kottwitz, *On the λ-adic representations associated to some
simple Shimura varieties*, Invent. Math. 108 (1992), p. 655. The transfer
argument uses the natural comparison in
`HarrisCMLambdaBettiNaturalityStatement` and the scalar and fixed-vector
comparisons in `HarrisTaylorCMSmallLevelHeckeScalarComparison` and
`HarrisTaylorCMSmallLevelHeckeSelfExtension`.
