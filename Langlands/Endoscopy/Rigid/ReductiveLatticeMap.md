# Comparison from a torus to the reductive lattice quotient

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of
Math. 184 (2016), §4.1, Fact 4.1 and the construction after Lemma 4.2
(printed pp. 578–580), and the final commutative square of Theorem 4.11
(p. 590); `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`.
The cocharacter-to-fundamental-group comparison uses the maximal-torus
calculation of [TorusFundamentalProof](../LocalDuality/TorusFundamentalProof.md).

Let `T` be a valid torus object and `X` a valid reductive object. For a
commuting square of group schemes with top arrow `T.q : S → S̄`, bottom
arrow `X.q : G → Ḡ`, and vertical arrows `f : S → G` and `fbar : S̄ → Ḡ`,
there is a linear map `ReductiveLattice.fromTorus` from `Ȳ_{+,tor}(T)` to
`Ȳ_{+,tor}(X)`. The square alone suffices on the lattice side; neither the
map between finite subgroups nor any cohomological hypothesis is used.

1. `fundamentalMap` packages `fundamentalGroupMap` with Galois equivariance
   from `algebraicFundamentalGroupMap`. Its composition law is the proved
   functor law for algebraic fundamental groups. `LocalDuality.torusFundamentalMap` from
   [TorusRestriction](../LocalDuality/TorusRestriction.md) composes
   this map with `LocalDuality.torusToFundamental`. Applied to a map of tori
   it is computed by the cocharacter map, by `LocalDuality.torusFundamental`
   with the whole target torus as maximal torus.
2. Applying these facts to the square shows that the composites
   `X_*(S) → X_*(S̄) → π₁(Ḡ)` and `X_*(S) → π₁(G) → π₁(Ḡ)` agree.
   Equivariance now sends each generator `σq(y) − q(y)` of the torus
   augmentation image into the reductive augmentation image. Thus
   `fromTorusQuotient` descends to the full quotients.
3. Choose a common level splitting `S̄` and acting trivially on `π₁(Ḡ)`.
   The latter condition is available by splitting the maximal torus of the
   chosen presentation of `π₁(Ḡ)` and using surjectivity of the projection.
   Fact 4.1, proved by `ybarPlusTorNorm`, represents the given torus torsion
   class by a cocharacter of norm zero at this common level. Galois
   equivariance shows that its image in `π₁(Ḡ)` also has norm zero. Its
   class therefore belongs to `YbarPlusTorRed`, by the definition as the
   span of classes with norm-zero representatives. Restricting the quotient
   map gives `fromTorus`.

The formula `fromTorus_val` is the representative formula used in
`IsKalethaReductiveFamily.extends_torus`. The construction alone does not
assert that `fromTorus` is surjective or identify its kernel.
