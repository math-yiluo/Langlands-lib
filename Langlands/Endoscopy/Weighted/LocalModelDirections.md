# Rational cocharacters and a pinning from a regular direction

The two cocharacters needed for a rational Levi and its chamber are
specified in `LeviDirections` by integral functionals on the abstract
character lattice. The arguments here translate these data into torus
and group scheme constructions.

* `exists_direction_of_weight` transports an invariant functional to the character
  lattice of the ambient torus over the separable closure. The perfect
  lattice pairing for a split torus gives a unique cocharacter with those
  evaluations. Moving the Galois action across the pairing and using the
  character-action equation shows that this cocharacter is fixed. The
  invariant-lattice theorem `galoisInvariantLattices` descends it to the
  base field. This step needs only the action on characters and applies
  before constructing any pinning. `exists_direction` specializes the
  evaluation formula to roots in the given Levi coordinates.
* `regularPinning` uses the pinning of
  `GaloisCompatiblePinningData.ofRegularCocharacterOfLocallyOfFiniteType`
  with the original torus and root datum. For `preserves_regularPinning`,
  the rational cocharacter makes positivity Galois-invariant. The ordinary
  root permutation therefore preserves the simple support, and its
  restriction there is exactly the action used in choosing the compatible
  root vectors.
* `quasiSplit_of_direction` takes the dynamic parabolic of the same rational
  cocharacter. Over the algebraic splitting extension its defining
  cocharacter is regular on the split maximal torus, so the parabolic is
  a geometric Borel by `isGeometricBorel_of_regular_of_isSplitTorus`.
  Descent of the geometric Borel property proves quasi-splitness.
