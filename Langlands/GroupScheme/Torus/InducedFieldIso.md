# Induced tori under isomorphisms of the ground field

`IsInducedTorus.baseChange_of_bijective` shows that base change along a field
extension `k → K` of degree one preserves induced tori. Let `E` be a finite
Galois splitting field of the `k`-torus `S` that carries a permuted basis of
characters. The proof makes `E` a `K`-algebra through the inverse isomorphism
`K ≃ k`. Then `E/K` is finite Galois, and `IsSplitTorus.baseChange_fieldTower_iff`
shows that `E` splits the base change. The character lattices are identified
by `characterLattice.scalarExtensionGaloisEquiv`, compatibly with the Galois
actions through `AlgEquiv.restrictScalarsHom`. `isInducedTorus_of_equivariant_basis`
then gives an induced torus.

`IsInducedTorus.baseChange_fieldIso` states the same for base change along
`Spec e` for a ring isomorphism `e : k ≃+* K`. It makes `K` a `k`-algebra by
`e` and applies the previous theorem.

The main case is the conjugate `S^σ` of an induced torus `S` over the
maximal unramified extension by an element `σ` of its Galois group over the
base field. This is the transport of induced tori used in the proof of Remark
B.10.15 in the corrections of 1 November 2024 to Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (2023).
