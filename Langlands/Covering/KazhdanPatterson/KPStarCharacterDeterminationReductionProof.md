# Determining a genuine representation from star values

`kpStarCharacterDeterminationReduction` proves the
[reduction statement](KPStarCharacterDeterminationReductionStatement.md).
The proof assumes the good regular support criterion and the local character
theorem. It uses no choice of splitting beyond the local splitting data of
the character determination statement.

## Comparison on the regular set

For each of the two irreducible admissible representations, use
`KPCharacterLocalIntegrabilityStatement` to choose a density for its
distribution character that gives its value above each regular semisimple
matrix. Write `p` for the cover projection.

`isGoodCoverElement_of_character_ne_zero` applies to any genuine smooth
representation on a locally profinite cocycle extension with a faithful
coefficient character. Suppose its character has nonzero value `a` at `g`.
If `p x` commutes with `p g`, then `x⁻¹ g x = k g` for a kernel element `k`.
By `HasCharacterValue.conjugate` the value there is `a`, and by
`hasCharacterValue_mul_left_of_scalar` it is also `ε(k) a`, identifying
`k` with its coefficient. Uniqueness of the local value and faithfulness
imply `k = 1`, so `x` commutes with `g`. Thus at a regular lift which is
not good, both chosen densities vanish.

For a good regular lift `g`, the support hypothesis writes `p g = p z · xⁿ`
with `z` central and `xⁿ` regular semisimple. Put `s = kpTwistedStarMap hn K H c x`.
Since `p s = xⁿ`, the element `g s⁻¹ z⁻¹` is in the central kernel, so
`w = g s⁻¹` is central. Translate the common character value at `s` by `w`.
Both representations multiply it by the same `ω(w)`. Uniqueness again
identifies the resulting value with each density at `g`.

## From values to an isomorphism

`ae_regularSemisimple_projection` pushes Haar measure forward by the
continuous surjective projection. Properness from `isProperMap_projection`
makes this a Haar measure on the linear group. The full-measure conclusion
of `regularSemisimpleOpenConull` therefore pulls back to the cover.
Consequently the two densities agree almost everywhere. Their integral
formulas give equal distributions on every Schwartz–Bruhat test function.
`CharacterSeparation.nonempty_equiv_of_distribution_eq` gives an equivalence
of the underlying representations. `SmoothRep.mkIso` and `ObjectProperty.isoMk`
turn it into the required isomorphism in the full genuine subcategory.
