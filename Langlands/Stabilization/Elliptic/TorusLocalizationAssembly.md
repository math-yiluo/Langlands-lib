# Assembling the local values of a torus

`torusLocalization_of_places` reduces the product formula of Langlands–Shelstad (6.3.1) to global torus duality and the realization of one local class at a time. Each realization must give a point of the adelic graph supported at the specified place and the prescribed adelic value there.

By `graph_of_assembled` the given adelic cocycle has the local classes obtained by applying the inverse of `classEquiv`. The finite-place support assertion of `adelicTorusLocalization` supplies a finite set outside which these classes are trivial. `finitePairing_spec` identifies the prescribed pairing with evaluation by a homomorphism, hence its value on the trivial class is one. Together with finiteness of the infinite places this proves finite multiplicative support.

At a complex place every automorphism of the local algebraic closure over the completion is the identity. The cocycle equation at the identity forces the value there to be one. Thus the class is trivial, and `complex_value` shows its pairing is one as well.

For the product assertion, use the character supplied by global duality. `assemble` computes its value on the given adelic class using the single-place realizations for the finite set and the real places. The equality `placeValues_prod` includes all the remaining places with value one. The specifying property of the character then gives `HasAdelicTorusValue` for the full product.
