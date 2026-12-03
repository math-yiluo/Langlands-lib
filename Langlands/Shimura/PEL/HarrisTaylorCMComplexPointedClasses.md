# Pointed Harris CM classes of actual complex points

`cmHarrisComplexPointedClassEquiv` identifies the complex points of a
geometric Harris CM level with the actual pointed numerical Weil-level
classes at the identity of `Spec ℂ`. The base point of this class tower
uses the restriction of the given embedding of the algebraic closure of
the CM field to the CM field. The first map is
`cmHarrisComplexModuliEquiv` for the represented presheaf. The second is
the evaluation of `cmFieldTestClassTowerIso` at the original level
underlying the small level.

The equivalence is natural for all small-level transporter arrows.
The proof combines the naturality of the geometric point comparison
with the naturality of the field evaluation isomorphism. The action
on the classes is the original rational-isogeny class map on the
original Weil-frame orbits.

This composition implements the complex field case of the pointed
moduli description in M. Harris and R. Taylor, *The Geometry and
Cohomology of Some Simple Shimura Varieties*, §III.1, printed p. 91
(PDF p. 99). Literature ID
`harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
`5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
