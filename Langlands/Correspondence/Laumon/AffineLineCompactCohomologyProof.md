# The arithmetic compact cohomology of the constant affine-line complex

`Langlands.Henniart.Laumon.affineLineCompactCohomology` proves
`AffineLineCompactCohomologyStatement`. For every finite field `k` and every
prime `ℓ` distinct from its characteristic, the compactly supported
pushforward of the unit along `𝔸¹_k → Spec k`, computed with the
compactification `𝔸¹_k ⊂ ℙ¹_k`, is the arithmetic complex `ℚ̄_ℓ(-1)[-2]` on
`Spec k`. This is the case `r = 1` of the compact-support calculation used in
the proof of Proposition (1.2.2.2) of Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil* (1987), p. 143.

## Proof

The module `Langlands.Correspondence.Laumon.ArithmeticAffineLineCohomology`
gives the calculation in the bounded constructible category:
`arithmeticAffineLineLowerShriekUnitIso` identifies
`boundedConstructibleLowerShriek` of the unit along `fourierLineStructure k`
with `boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-2)`. That
functor is defined with the compactification `compactificationOverField`
chosen by weil-conjectures, whereas the statement uses
`affineTraceLineCompactification`, and the statement lives in the ambient
derived category of `ℚ̄_ℓ`-modules on `Spec k`. Two comparisons from
weil-conjectures bridge the difference:

1. `boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl`, the
   independence of the bounded constructible compactly supported pushforward
   from the compactification, evaluated at the unit, passes from the
   projective-line compactification to the chosen one;
2. `boundedConstructibleLowerShriekOfCompactificationCompatibility`, evaluated
   at the unit, identifies the image in the ambient derived category of the
   bounded constructible pushforward for the projective-line compactification
   with `rightDerivedLowerShriekOfCompactification` of the ambient unit.

The inclusion of the bounded constructible category sends the unit to the
unit and `boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-2)` to
`(shiftFunctor _ (-2)).obj (tateTwistDerived (Spec k) ℓ (-1))` by definition,
so the composite of the inverse of (2) with the image of (1) followed by
`arithmeticAffineLineLowerShriekUnitIso` is an isomorphism of the required
type.
