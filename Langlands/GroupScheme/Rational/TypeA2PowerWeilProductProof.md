# Weil restriction factors of a simply connected group of absolute type A₂^J

`simplyConnectedTypeA2PowerWeilProduct` proves
`SimplyConnectedTypeA2PowerWeilProductStatement.{u}`. It constructs the
product by descending the geometric almost-simple factors, as in the
decomposition of Conrad, Gabber and Prasad, *Pseudo-reductive groups*,
Proposition A.5.14. The [statement module](TypeA2PowerWeilProduct.md) gives
the source comparison.

`nonempty_typeA2WeilProduct_of_numbering` takes a decomposition after
scalar extension to a separably closed Galois field `L` and a numbered
Tits index of type A₂ for each stabilizer-field factor. The geometric
factors are partitioned into orbits under the Galois group
of `L/k`. For each orbit, take the fixed field of the
stabilizer of a representative and the descended simply connected,
absolutely almost-simple group over that field. The field is finite
separable over the ground field. The Weil restriction of this group
becomes the subproduct on that orbit after extending scalars to `L`.

Regrouping the geometric factors gives an isomorphism from the ambient
geometric group to the product of the orbit subproducts. Its inverse
identifies each orbit factor insertion with the corresponding subproduct
inclusion. After composing with the base-change comparisons for the
Weil restrictions, each factor insertion therefore recovers a
homomorphism over the ground field. Galois compatibility follows on
those insertions by naturality of the descent isomorphisms. The
insertions determine homomorphisms from the product, so
`Descent.GaloisHom.iso` descends the full isomorphism. The construction
also gives the empty product when there are no geometric factors.

`exists_factorStabilizer_numbering` gives the required indices for a
supplied geometric decomposition over the separable closure. Every
geometric factor contains a simple root. The proof projects the
ambient maximal torus to that factor and uses the induced base to find
an ambient simple vertex belonging to it. A Cartan edge preserves the
block coordinate in `IsTypeA2Power`, and the two vertices of an A₂
block have a nonzero off-diagonal pairing. Thus the Cartan component
of the chosen vertex is exactly that block, with the second coordinate
giving its numbering by `Fin 2`. The actual Tits index of the
stabilizer-field descent inherits this numbering and its Cartan entries
through `descendedComponentPinning`.

The theorem applies the product construction over the separable closure,
using its simply connected almost-simple decomposition and the indices
provided by `exists_factorStabilizer_numbering`.
