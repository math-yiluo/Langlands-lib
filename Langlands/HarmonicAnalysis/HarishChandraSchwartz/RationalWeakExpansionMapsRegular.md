# The forward component maps of the weak constant term at a regular unitary twist

In the proof of Waldspurger's Proposition V.1.1 (assertion (1), printed p. 289), each Weyl index
`s` gives an `M'`-map from the Jacquet module along `P' = M'U'` of the induced representation
`I_P^G(ω)` to the lower induced representation `I^{M'}_{M'∩s·P}(sω)`. It is the class of `v`
sent to the vector `v_s(m') = δ_{P'}(m')^{-1/2} (J_{P_s|s·P}(sω) λ(s) v)(m')`: left translation
`λ(s)` by a representative of `s`, the auxiliary standard intertwiner `J_{P_s|s·P}(sω)`, and
restriction to `M'` with the factor `δ_{P'}^{-1/2}`. Waldspurger proves that this map is nonzero
using Proposition IV.2.2. The source is Waldspurger, *La formule de Plancherel pour les groupes
p-adiques (d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003).

This module builds this map for the representation of the weak constant-term expansion. Here
`ω = π ⊗ z` is the twist of an irreducible admissible representation `π` of `M(F) = M_I(F)` by a
unitary unramified character `z`. The auxiliary intertwiner is the continued intertwiner at the
parameter of `z`, and the source and target are read through the vector transports of the
module `RationalWeakExpansionCValueVectorForm`.

## Setting

The setting is the one of `RationalWeakExpansionCValueVectorForm`: a connected reductive `G` over
a nonarchimedean local field, a maximal split torus `i`, a generic cocharacter `ν`, simple-root
sets `I` and `I'`, a standard cocharacter `ζ` of `I`, a normalizer point `n` with
`n M_I n⁻¹ ⊂ M_{I'}`, a standard cocharacter `ζ'` of `I'`, a compact open subgroup `K` of
`G(F)` in Iwasawa position with respect to the minimal standard parabolic, and an irreducible
admissible representation `π` of `M(F)`. For a unitary unramified character `z` of `M(F)` let
`x = Φ⁻¹ z` be its transported parameter, as in `vectorSourceEquiv`. The positive continued pair
`ppos` is a `ContinuedPair` of the auxiliary standard integral of the positive factor, that is,
of the cocharacter `ζ'` (whose centralizer is `M_{I'}` by `outerCentralizer_pos`), on the
conjugate of `π`. The
hypothesis `hppos` says that the auxiliary parameter `par₊ x` lies in the regular region of
`ppos`.

## Declarations

- `regularForwardJacquetMap … π z ppos hppos`: an intertwiner of representations of
  `M'(F) = standardLeviPoints i ν I'`. Its source is the ordinary normalized Jacquet module
  `Jacquet.normalizedActionOfModulus` along `U'(F) = standardUnipotentPoints i ν I'`, with the
  modulus `standardRadicalModulus i ν I'`, of the induced representation
  `I_P^G(π ⊗ z)`. Here `I_P^G(π ⊗ z)` is the normalized induction of
  `unitaryOrbitTwistRepresentative νM π z`. Its target is
  `lowerInducedLeviRepresentation … π z` (module `RationalWeakExpansionLowerInducedLevi`), the
  lower induced representation `I^{M'}_{M'∩s·P}(s(π ⊗ z))` as a representation of `M'(F)`. It is
  `continuedForwardJacquetMap` (module `RationalWeakExpansionMapsForward`) with `B = π`, the
  cocharacter `ζ'` and `outerCentralizer_pos`, the parameter `x`, the source equivalence
  `E = vectorSourceEquiv … π z`, and the output map `S = vectorLowerEquiv … π z`. The target of
  `continuedForwardJacquetMap` for this `S` is `lowerInducedLeviRepresentation … π z` by
  definition.
- `regularForwardJacquetMap_mk`: on the class of `v` along `U'(F)` the map takes the value
  `vectorLowerEquiv … π z (cFactorOfMap … (π ⊗ Φ x) (cFactorContinuedIntertwiner … π ppos x hppos)
  (vectorSourceEquiv … π z v))`. This is the vector called `A₊(z, v)` in
  `cFactorContinued_vector_pos` and `cValueTensorCoefficient_vectorForm` of
  `RationalWeakExpansionCValueVectorForm`. It is a special case of
  `continuedForwardJacquetMap_mk`.
- `regularForwardJacquetMap_ne_zero`: the map is nonzero for every `z` and every positive
  continued pair regular at `par₊ x`. The carrier of `π` is nontrivial because `π` is irreducible
  (`Langlands.CuspidalSupport.QuasicuspidalEmbedding.nontrivial_of_isIrreducible`), and `vectorLowerEquiv` is an equivalence, hence
  injective. The result follows from `continuedForwardJacquetMap_ne_zero`.

The nonvanishing here is proved only at parameters where some continued pair of the positive
factor is regular. This is the role that Proposition IV.2.2 plays in Waldspurger's argument.

## Implementation notes

As in `RationalWeakExpansionMapsForward`, the declarations raise `maxHeartbeats` to a finite
bound of four or eight million, since each elaborated application of the descended continued
factor unfolds the Levi group scheme.
