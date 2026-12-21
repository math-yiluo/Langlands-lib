# The rational splitting of a torus

Let $H$ be a torus over a field $F$ and let $K$ be a separable closure.
The $F$-splitting used in Langlands–Shelstad, *On the definition of
transfer factors*, §2.3, consists in this case of the torus itself,
with no simple root vectors. `torusSplitting F K H hH` realizes this
specialization in the type `GaloisPinningData`. It uses the identity
inclusion over $F$. In particular its geometric cocharacter lattice
is literally $X_*(H_K)$, with no further transport.

`isMaximalTorus_identity` takes a maximal torus of $H$, uses that its
inclusion is an isomorphism, and precomposes by the inverse. After
base change the identity inclusion stays maximal and the torus splits.
`rootDatumExistence` supplies a finite reduced root datum for that very
inclusion. The general constructions `RootDatumBase.base` and
`RootPinning.ofSplitMaximalTorus` furnish a base and a pinning.

`torusSplitting_isEmpty` proves that the root index type is empty.
Indeed the roots of the datum are the geometric roots of the inclusion,
and the ambient group is commutative. It follows that each Galois
automorphism preserves the base and that all compatibility requirements
on normalized simple root homomorphisms are vacuous. This proves
`torusSplitting_isRational` in the sense of
`TransferFactor.IsRationalSplitting`.

The construction takes affineness as an instance and the rationality
lemma also uses the locally finite type instance of the group. Neither
requires the torus to split over $F$.
