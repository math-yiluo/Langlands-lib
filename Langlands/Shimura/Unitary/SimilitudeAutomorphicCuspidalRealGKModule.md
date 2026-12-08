# The Harris real representation on a cuspidal closure

Let `Φ₁`, `W`, and `P` be as in
`SimilitudeAutomorphicCuspidalRealRepresentation`. On the `K_∞`-finite subspace
of `P`, `D.cuspidalFiniteLie` transports the Lie action on the twisted copy of
`W` along `D.cuspidalFiniteEquiv`. The restricted actions on this copy satisfy
the `(𝔤_ℂ, K_∞)` compatibility from `SimilitudeAutomorphicGKModule`.
Conjugating both actions gives `isGKModule_cuspidalFiniteLie`.

On the finite vector represented by `φ ∈ W`, the transported Lie action is
represented by `π₁(X)φ + λₛ(X)φ`, where `π₁` is the Lie action on forms of trivial
positive real character and `λₛ` is `D.multiplierCpowLieCharacter C s`. This
follows from the Lie action on the multiplier twist. Along the exponential
path for a real tangent vector `X`, the curve of translates in `L²([GG])` is a
product of the scalar multiplier character and the untwisted orbit of `Φ₁ φ`.
The product rule, the derivative of the multiplier character, and the untwisted
derivative in `SimilitudeAutomorphicCuspidalClosure` give the transported Lie
action at `1 ⊗ X` as its derivative. Surjectivity of `D.cuspidalFiniteMap`
gives the derivative formula on the entire finite part. The inclusion of `P`
in `L²([GG])` preserves the norm, so the formula also holds as a derivative in `P`.

The definition `D.cuspidalRealRepresentation` packages the closed Hilbert space,
the continuous topologically irreducible admissible real action, the
`(𝔤_ℂ, K_∞)` structure of its finite vectors, and the derivative compatibility
as a `KottwitzReal.RealRepresentation`.
