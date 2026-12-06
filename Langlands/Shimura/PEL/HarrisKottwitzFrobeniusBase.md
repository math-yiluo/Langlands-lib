# Base maps for geometric Frobenius specialization at a Harris place

The smooth proper comparison used in §5 of Kottwitz's *On the λ-adic
representations associated to some simple Shimura varieties* (Invent. Math.
108, 1992) compares the actions on the geometric generic and special fibres.
This module describes the bases of those fibres using the spectral valuation
on the algebraic closure of the completion of a number field at a finite place.

The valuation ring of the completed closure is henselian by
`LocalGalois.Separable.sepClosed_henselian`, and its residue field is
algebraically closed by `LocalGalois.residue_isAlgClosed`. The embedding of the
place localization is local because the strict inequalities in the global
valuation and the spectral valuation agree under the embedding. The induced
residue map therefore defines a geometric point of the closed fibre. On the
generic side, the map to the completed closure factors through the chosen
embedding of the global algebraic closure.

The integer automorphism attached to a local Galois element fixes the base
localization and commutes with the maps to the ambient field and the residue
field. The characterization of the chosen geometric Frobenius lift shows
that the inverse of its `j`-th power acts on residues by raising to the
`j`-th power of the residue cardinality.
