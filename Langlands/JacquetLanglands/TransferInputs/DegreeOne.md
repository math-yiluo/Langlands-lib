# Degree-one Jacquet–Langlands transfer

For a central division algebra of dimension one over `F`, the algebra map is an isomorphism.
If a unit of the algebra corresponds to `g ∈ GL₁(F)`, the degree-one characteristic polynomial
annihilates the unit and identifies it with the scalar `det g`. This is
`Corresponds.algebraMap_determinant_eq`.

The proof of `exists_unitaryDivisionTransfer_one` uses the given unitary scalar character `ω` of
`B`. Since every unit is scalar and the orbit of a nonzero vector in `B` spans, `B` is a line.
The stabilizer of this vector gives the open kernel of `ω`. The split partner is the character
representation of `ω ∘ det` on a line, lifted to the prescribed carrier universe. The identity of
the two scalars gives equal traces at matching elements. These traces give the local character
values of the two finite-dimensional smooth representations.

The split partner is square-integrable by `isSquareIntegrable_one_of_unitaryCentralCharacter`.
All absolute matrix coefficients are constant on the one-point central quotient, which has
finite Haar measure. This gives the elementary degree-one case of the correspondence of
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*, introduction
§c (printed p. 34).
