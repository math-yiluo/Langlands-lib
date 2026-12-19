# Tower and residue comparisons for the arithmetic torus class

These lemmas relate the field and cocharacter conventions used for the
arithmetic Frobenius formula in `ArithmeticTorusClass`.

* `unramified_le` applies `finiteUnramifiedMaximality` to put any finite
  arithmetically unramified intermediate field of the separable closure
  inside the fixed field of inertia.
* `restrict_frobenius` identifies the restriction of an arithmetic Frobenius
  lift to a finite Galois unramified stage with `finiteUnramifiedFrobenius`.
  The residue action is faithful there. After embedding the residue field
  of this stage in that of the separable closure, compatibility with restriction
  reduces the equality to the power map with exponent the cardinality of
  the base residue field. The equivalence with the algebraic closure of the
  base residue field transports the given absolute residue condition to this
  power identity.
* `extend_eq_tower` compares `extendGeometricCocharacters` with
  `cocharacterLattice.towerExtension` for a tower of fields. Both extend
  the cocharacter by base change. The comparison isomorphisms for the torus
  agree because their underlying maps have the same two projections from
  the pullback. The first projection uses the composition law for base
  change and the second is the structural morphism.
