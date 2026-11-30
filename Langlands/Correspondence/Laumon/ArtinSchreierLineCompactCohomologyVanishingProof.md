# Vanishing of arithmetic compact cohomology for a nontrivial Artin–Schreier line

`Langlands.Henniart.Laumon.artinSchreierLineCompactCohomologyVanishing` proves
`ArtinSchreierLineCompactCohomologyVanishingStatement`. For a finite field `k`,
a prime `ℓ` distinct from its characteristic and a nontrivial additive
character `ψ` of `k`, the compactly supported cohomology of the
Artin–Schreier sheaf `Lψ(x)` on `𝔸¹_k`, placed in degree `0` and computed
with the compactification `𝔸¹_k ⊂ ℙ¹_k`, is zero as an object of the derived
category of `ℚ̄_ℓ`-modules on `Spec k`. This is the vanishing (1.1.3.4), p. 139,
of Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles
et conjecture de Weil* (1987), used in the proof of Proposition (1.2.2.2),
pp. 142–143.

## Proof

The module `Langlands.Correspondence.Laumon.ArithmeticArtinSchreierVanishing`
proves the vanishing in the bounded constructible category:
`isZero_arithmeticArtinSchreierCompactCohomology` states that
`boundedConstructibleLowerShriek` along `fourierLineStructure k` kills
`boundedConstructibleArithmeticArtinSchreierLine k ℓ (condensedFourierCharacter k ℓ ψ)`,
the degree-zero complex of the character summand
`condensedArtinSchreierSheaf` of the Artin–Schreier covering. Its proof there
is by the character projectors of the covering, and does not use a comparison
with Weil sheaves. Three identifications transfer it to the statement.

1. `boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl`, the
   independence of the bounded constructible compactly supported pushforward
   from the compactification, passes from the compactification
   `compactificationOverField` used by `boundedConstructibleLowerShriek` to
   `affineTraceLineCompactification`, the one in the statement. The
   pushforward for the projective-line compactification therefore also kills
   the bounded constructible Artin–Schreier line.
2. The inclusion of the bounded constructible category into the ambient
   derived category preserves zero objects, and
   `boundedConstructibleLowerShriekOfCompactificationCompatibility` identifies
   the image of that pushforward with
   `rightDerivedLowerShriekOfCompactification` applied to the underlying
   complex, which is the degree-zero complex of `condensedArtinSchreierSheaf`.
3. `artinSchreierCoordIso` identifies `artinSchreierLine k ℓ ψ`, the
   Artin–Schreier sheaf of the coordinate function, with
   `condensedArtinSchreierSheaf` for the character
   `condensedFourierCharacter k ℓ ψ`: the coordinate classifies the identity
   of the affine line. Applying the degree-zero embedding and the ambient
   compactly supported pushforward to this isomorphism gives the statement.
