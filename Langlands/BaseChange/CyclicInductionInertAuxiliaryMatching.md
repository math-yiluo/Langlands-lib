# Auxiliary matching in the global coordinates at an inert finite place

Henniart and Herb use auxiliary matching tests at unramified inert places in
§§7.9 and 8.3–8.4 of *Automorphic induction for GL(n) (over local non-Archimedean fields)*.
`CyclicInductionInertPlaceAuxiliaryMatchingStatement` puts the compact auxiliary
pair in the local coordinates of global cyclic induction. It uses the restriction
embedding from the scalar extension of the global basis, the local Hecke component
on the determinant, and `cyclicInductionPlaceFactor` with the global phase element.
The pair has vanishing constant terms, regular elliptic support after restriction
on the upper side, and a nonzero upper orbital integral at a point with regular
elliptic image.

The unique-place tensor isomorphism transports the generator, basis and phase
element to the completion upstairs. The ramification-index hypothesis supplies
the unramified condition on the two p-adic fields, and the finite Hecke component
has kernel equal to the local norm subgroup. Apply `cyclicInductionAuxiliaryCompactMatching`
with pushed-forward Haar measures. Pullback along the matrix group isomorphisms
preserves compactness, local constancy and vanishing constant terms. The basis
coordinates give the commutation with restriction, and the product-formula
absolute value at the finite place is the residue-normalized absolute value.
These identify the transported matching relation with the global local factor.
Transport the compatible upper centralizer and quotient measures to retain the
nonzero orbital integral.
