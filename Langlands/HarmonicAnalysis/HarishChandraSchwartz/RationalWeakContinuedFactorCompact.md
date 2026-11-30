# The continued Jacquet factor on compact pictures

In the proof of Waldspurger's Proposition V.1.1 (*La formule de Plancherel pour les groupes
p-adiques, d’après Harish-Chandra*, printed p. 289), each factor of the c-map is the Jacquet
descent of a translated standard intertwining operator, taken at parameters where the operator
is defined by rational continuation rather than by its integral. This module compares that
descended map with the continuation of the factor in the fixed compact pictures.

The data are those of `cFactorContinuedIntertwiner` in the module
`RationalWeakContinuedFactorJacquet`: a `ContinuedPair` `p` for the auxiliary pair of
parabolic subgroups with the conjugated inducing representation, and a parameter `z` of the
original Levi whose transport by `factorParameterIso` lies in the regular region of `p`.

`cFactorContinuedOnCompact` is the linear map between the compact picture of the original
induced representation and the compact picture of the lower induced representation given by
the composition of

* `cFactorCompactTranslation` at `z`,
* the continued compact operator `p.presentation.continuedOperator` at the transported
  parameter,
* `cFactorCompactRestriction` at `z`.

It has the same shape as `cFactorOnCompact` in the module `RationalWeakExpansionFactorCompact`,
with the compact integral replaced by its continuation.

`cFactorContinuedOnCompact_eq` states that this map is equal to `cFactorOfMap` of the
continued intertwiner `cFactorContinuedIntertwiner`, read in the compact charts: the inverse
of the compact chart of the original normalized induction at the twist by `z` on the source
side, and on the target side the equivalence induced by `twistPullbackEquiv` followed by the
compact chart of the lower normalized induction at the conjugated character. By
`cFactorJacquetHomOfMap_mk`, `cFactorOfMap` of this intertwiner is the value of
`cFactorContinuedJacquetHom` on Jacquet classes of original vectors, so the theorem expresses
the descended continued factor on such classes through the continued compact operator.

## Proof

`cFactorContinuedIntertwiner` is by definition the conjugate of `ContinuedPair.operator` by
the two equivalences `CoefficientConjugation.leviInductionCongr` induced by
`factorConjugateTwistEquiv`. The private lemma `leviInductionCongr_toLinearEquiv` identifies
their underlying linear equivalences with `StandardIntertwining.inducedLeviLinearEquiv`, the
form used in `cFactorCompactTranslation` and `cFactorCompactRestriction`. The equality of the
continued intertwiner with the conjugated operator is proved as an equality of intertwining
maps and then applied to a vector; the two compositions are unfolded one at a time.

`ContinuedPair.operator_compact` says that the compact charts of the auxiliary pair carry
`ContinuedPair.operator` to `continuedOperator`. Inserting the target chart and its inverse
after the operator and applying this identity gives the composition of the three maps in the
definition of `cFactorContinuedOnCompact`; the remaining comparison of the outer maps holds by
unfolding the definitions of the compact translation and restriction.
