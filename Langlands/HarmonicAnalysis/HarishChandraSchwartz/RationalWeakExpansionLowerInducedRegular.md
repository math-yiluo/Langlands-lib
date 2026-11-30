# The lower induced representations of the weak expansion at a regular unitary twist

This module defines the representations of `M'(F)` used in Waldspurger's
Proposition V.1.1 and states their irreducibility and pairwise inequivalence at a
regular unitary twist. It contains two definitions and one proposition, and no
proof of the proposition.

Source: J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), section V.1, proof of
Proposition V.1.1 (printed p. 289): "Les représentations
`I^{M'}_{M'∩s·P} sω` étant irréductibles et deux à deux non isomorphes
(Propositions IV.2.2 et III.4.1), `α` est surjective."

## Setting

The setting is that of `RationalWeakExpansionRegularPointInputs`. `G` is connected
reductive over a nonarchimedean local field `F`, `i : T → G` is a maximal split
torus, `ν` is a generic cocharacter, and `I`, `I'` are sets of simple roots. `M`
denotes the standard Levi `M_I` with rational points `M(F) = standardLeviPoints i ν
(rootSet i ν I)`, a subgroup of `G(F)`; `M'` denotes the standard Levi scheme
`lowerAmbient i ν (rootSet i ν I') = Standard.leviScheme i ν (rootSet i ν I')`.
`ζ` is a standard cocharacter for `I`, and `π` is an irreducible admissible
representation of `M(F)` with carrier in an arbitrary universe `uV`.

An element `n` of `normalizerPoints i` with
`hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I')`
represents a Weyl element `s` with `s·M ⊂ M'`. The published
`lowerCocharacter i ν (rootSet i ν I') ζ n` is the conjugate cocharacter `χs` inside
`M'`; its dynamic Levi `levi χs ⊂ M'(F)` is `(s·M)(F)` and its dynamic parabolic is
`(M' ∩ s·P)(F)`. The published `lowerLeviConjugation` is the isomorphism
`e : M(F) ≃ (s·M)(F)`, `m ↦ n m n⁻¹`, and `lowerUnramifiedCharacterConjugation`
sends an unramified character `z` of `M(F)` to `sz = z ∘ e⁻¹`.

## Definitions

* `lowerTwistedRepresentation hG hi hν I I' hζ n hn π z`, for a unitary unramified
  character `z` of `M(F)`: the smooth representation `s(π ⊗ z)` of `(s·M)(F)` on the
  space of `π`. It is the pullback of `π` along `e⁻¹`, twisted by `sz`. Its action
  is `m' ↦ z(e⁻¹ m') π(e⁻¹ m')`.
* `lowerInducedRepresentation hG hi hν I I' hζ n hn π z`: the normalized induction
  of `lowerTwistedRepresentation` to `M'(F)` along the decomposition
  `decomposition χs` of the dynamic parabolic of `χs`. This is
  `I^{M'}_{M'∩s·P}(s(π ⊗ z))`. Its carrier lies in universe `max u uV`. It is the
  object to which `lowerCompactCoefficient` (module
  `RationalWeakExpansionRegularPointInputs`) applies
  `CompactInduction.coefficientMap`: both use the same decomposition and the same
  twisted inducing representation.

Both are reducible abbreviations, so the displayed expressions can be used in their
place.

## The proposition `LowerInducedRegularStatement`

Parameters: `hG hi hν I I' hζ`, a split component `sc : Tc → Standard.leviScheme i ν
(rootSet i ν I)` of the Levi scheme with `hs : IsSplitComponent sc`, the
representation `π`, and a Haar measure `mu` on `M(F) ⧸ CM`, where
`CM = rationalLeviSplitCenter I sc` is the image of the split component. The
quotient carries a measurable structure and a Borel-space instance.

Hypotheses: `π` is square integrable modulo `CM` for `mu`
(`IsSquareIntegrableModCentralSubgroup`), and `z` is a regular unitary twist,
`z ∈ regularUnitaryTwists i ν I π.obj`. By the definition in
`RationalWeakExpansionRegularIdentity`, this says that `π ⊗ z` is regular for the
literal normalizer of `M(F)` in `G(F)`: no normalizer element outside `M(F)` fixes
its isomorphism class.

Conclusion, three parts.

1. For every `n` and `hn` as above, `lowerInducedRepresentation … n hn π z` is
   admissible and irreducible.
2. For two such pairs `(n₁, hn₁)` and `(n₂, hn₂)`, if the two lower induced
   representations are equivalent (there is a `Representation.Equiv` between them),
   then the class of `n₂ n₁⁻¹` in the relative Weyl group lies in
   `lowerWeylSubgroup i ν (rootSet i ν I')`, the image `W^{M'}` of the normalizer
   points lying in `M'(F)`.
3. For every system of representatives
   `R : Representatives i ν (rootSet i ν I) (rootSet i ν I')` and Weyl indices
   `s ≠ t`, there is no equivalence between the lower induced representations of
   `R.normalizer s` and `R.normalizer t`.

## Relation to the source

The source asserts irreducibility and pairwise non-isomorphism of the
`I^{M'}_{M'∩s·P} sω` for `s` in the index set of the sum of V.1.1 and `ω = π ⊗ z` a
`G`-regular point of the orbit. Part 1 gives the irreducibility, for every
normalizer representative of every admissible Weyl element, together with
admissibility, which the source uses without comment. Part 3 is the pairwise
non-isomorphism, for the Library's index type `WeylIndex`, the quotient of the
admissible Weyl elements by left multiplication by `W^{M'}`. Part 2 is the form of
the same assertion that does not depend on a choice of representatives; part 3
follows from it by `weylIndexMk_eq_iff`.

Regularity is the Library's `IsNormalizerRegular` form of the source's
`G`-regularity, as in `regularUnitaryTwists`. Square integrability is modulo the
image of a split component, with an explicit Haar measure on the quotient, as in
the other statements of the weak expansion.
