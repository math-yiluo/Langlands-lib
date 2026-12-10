# Isotypy for the restricted product

`Langlands.RestrictedTensor.LocalIsotypyAssembly` concerns a representation
\(\pi\) of the restricted product of groups \(G_i\) with reference subgroups
\(H_i\). Take local representations \(\tau_i\) and vectors \(w_i\) fixed by
\(H_i\) outside a finite set \(E\). Assume each \(\tau_i\) is irreducible, its
self-intertwiners are scalar, and \(w_i\) is nonzero. Assume that the images of
intertwiners from \(\tau_i\) span the restriction of \(\pi\) to \(G_i\), and
that the \(H_i\)-fixed space of \(\tau_i\) lies on the line through \(w_i\) at
almost all indices. Every vector of \(\pi\) must be fixed by a full reference
tail, meaning all tuples trivial on some finite set and in \(H_i\) elsewhere.
Under these hypotheses the images of intertwiners from the restricted tensor
product of the \(\tau_i\) span \(\pi\).

The result extends the local evaluation argument in
`Langlands.Representation.CommutingFamilyUniqueness` using full-group
equivariance from
`Langlands.Representation.RestrictedTensor.CyclicEvaluationEquivariant`.
At one place, lift a vector through the surjective isotypic evaluation map.
Write the lift in a basis of the local type, with finite support. Jacobson
density supplies group algebra operators that extract each supported
coefficient and replace the basis vector by \(w_i\). Irreducibility supplies
operators that send \(w_i\) back to each basis vector. The resulting terms
sum to the original vector.

For an ambient vector, take a finite set containing \(E\), the exceptions to
the fixed-line condition, and the coordinates needed to fix the vector by a
full reference tail. Outside this set the local evaluation map expresses the
vector as an intertwining image of \(w_i\). Successive coordinate extractions
inside the finite set preserve this property at the other coordinates, and
they commute with the full tail fixing the vector. When a vector is an image
of \(w_i\) at every coordinate, the local intertwiners take values in its
cyclic local subrepresentations. Their restricted tensor map, followed by
cyclic evaluation, takes the all-reference tensor to that vector and
intertwines the full restricted product. The span of these images is stable
under the local group algebra operators, so reconstruction places the
original ambient vector in that span.
