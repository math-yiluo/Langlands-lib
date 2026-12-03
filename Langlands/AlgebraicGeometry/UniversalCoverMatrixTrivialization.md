# Stalk coordinates for a loop cocycle

`coverStalkCoordinates` sends a column of coefficients to the stalk of a
lisse `ℓ`-adic sheaf by taking the associated constant section in a
trivialization on the universal cover and restricting to the geometric
point. `bijective_coverStalkCoordinates` uses the identification of sections
on the universal cover with the stalk, and the description of sections in
the trivialization over the connected cover. The hypothesis `hU` supplies a
finite free trivialization on the chosen universal cover for each geometric
point of the fixed algebraic-closure type and each lisse sheaf.

Under `hU`, `coverStalkCoordinates_intertwines` assumes that the transition
matrix on the double overlap is the loop cocycle of the matrix monoid
homomorphism `R` on automorphisms of the fibre functor, with continuous
entries. Write `τ_g` for transport along `g`. Restriction along `τ_g⁻¹`
pulls the transition back by the ordered map \(x \mapsto (\tau_g^{-1}x,x)\).
This map factors through the graph of `τ_g` by precomposition with
`τ_g⁻¹`, so its loop is `g` and the pulled-back matrix is `R g`. The
restriction formula for a free section gives the stalk action as matrix
multiplication in the chosen coordinates.

For a connected regular locally Noetherian quasi-compact scheme,
`exists_trivialization_of_monodromyMatrices` starts from the matrices of the
monodromy of a supplied lisse sheaf in a supplied stalk basis. The loop
cocycle gives a lisse sheaf with its trivialization on the universal cover
by `exists_iso_transitionMatrix_eq`. The scheme hypotheses give `hU`.
The coordinate formula identifies the stalk representation of the descended
sheaf with that of the supplied sheaf. Fullness of monodromy lifts this
identification, and bijectivity on the stalk makes the resulting morphism an
isomorphism. The conclusion retains the equality of the transition matrix
and the loop cocycle on the double overlap.
